import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R1_H2_R1_H2_R3
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! Independent finite covering proof. Parent reduction: @DPS0340, PR #78736. -/

namespace U1Color

open Finset

def Good (A : Finset ℕ) : Prop :=
  ¬ ∃ a d : ℕ, 0 < d ∧ a ∈ A ∧ a+d ∈ A ∧ a+2*d ∈ A

def completion (q : Sym2 ℕ) : ℕ := 2*q.sup-q.inf

def hull (A : Finset ℕ) : Finset ℕ := A.sym2.image completion

lemma good_empty : Good ∅ := by simp [Good]

lemma good_subset {A B : Finset ℕ} (h : A ⊆ B) (hB : Good B) : Good A := by
  rintro ⟨a, d, hd, h0, h1, h2⟩
  exact hB ⟨a, d, hd, h h0, h h1, h h2⟩

lemma hull_mono {A B : Finset ℕ} (h : A ⊆ B) : hull A ⊆ hull B :=
  image_mono completion (sym2_mono h)

lemma self_mem_hull {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) : a ∈ hull A := by
  apply mem_image.mpr
  refine ⟨s(a,a), mk_mem_sym2_iff.mpr ⟨ha,ha⟩, ?_⟩
  simp [completion]
  omega

lemma completion_mem {A : Finset ℕ} {a d : ℕ} (ha : a ∈ A) (hb : a+d ∈ A) :
    a+2*d ∈ hull A := by
  apply mem_image.mpr
  refine ⟨s(a,a+d), mk_mem_sym2_iff.mpr ⟨ha,hb⟩, ?_⟩
  simp only [completion, Sym2.sup_mk, Sym2.inf_mk]
  change 2*max a (a+d)-min a (a+d) = a+2*d
  omega

lemma greedy_bounded (n : ℕ) : ∀ S : Finset ℕ, (∀ x ∈ S, x < n) →
    ∃ A : Finset ℕ, A ⊆ S ∧ Good A ∧ S ⊆ hull A := by
  induction n with
  | zero =>
    intro S hS
    have he : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact Nat.not_lt_zero _ (hS x hx)
    subst S
    exact ⟨∅, subset_rfl, good_empty, by simp⟩
  | succ n ih =>
    intro S hS
    by_cases hn : n ∈ S
    · obtain ⟨A, hA, hgood, hcover⟩ := ih (S.erase n) (by
        intro x hx
        obtain ⟨hxn, hxS⟩ := mem_erase.mp hx
        have := hS x hxS
        omega)
      have hAS : A ⊆ S := hA.trans (erase_subset _ _)
      have hlt : ∀ x ∈ A, x < n := by
        intro x hx
        obtain ⟨hxn, hxS⟩ := mem_erase.mp (hA hx)
        have := hS x hxS
        omega
      by_cases hadd : Good (insert n A)
      · refine ⟨insert n A, insert_subset hn hAS, hadd, ?_⟩
        intro x hx
        by_cases hxn : x = n
        · subst x
          exact self_mem_hull (mem_insert_self _ _)
        · exact hull_mono (subset_insert _ _) (hcover (mem_erase.mpr ⟨hxn,hx⟩))
      · have hbad := not_not.mp hadd
        obtain ⟨a,d,hd,h0,h1,h2⟩ := hbad
        have hupper : a+2*d ≤ n := by
          obtain h | h := mem_insert.mp h2
          · omega
          · have := hlt _ h; omega
        have ha : a ∈ A := (mem_insert.mp h0).resolve_left (by omega)
        have hb : a+d ∈ A := (mem_insert.mp h1).resolve_left (by omega)
        have hc : a+2*d = n := by
          obtain h | h := mem_insert.mp h2
          · exact h
          · exact False.elim (hgood ⟨a,d,hd,ha,hb,h⟩)
        refine ⟨A,hAS,hgood,?_⟩
        intro x hx
        by_cases hxn : x = n
        · rw [hxn, ← hc]
          exact completion_mem ha hb
        · exact hcover (mem_erase.mpr ⟨hxn,hx⟩)
    · apply ih S
      intro x hx
      have hlt := hS x hx
      have hne : x ≠ n := by
        rintro rfl
        exact hn hx
      omega

lemma two_choose (n : ℕ) : 2 * Nat.choose (n+1) 2 = n*(n+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

lemma greedy_size (S : Finset ℕ) :
    ∃ A : Finset ℕ, A ⊆ S ∧ Good A ∧ 2*S.card ≤ A.card*(A.card+1) := by
  obtain ⟨A,hAS,hgood,hcover⟩ := greedy_bounded (S.sup id+1) S (by
    intro x hx
    exact Nat.lt_succ_iff.mpr (Finset.le_sup (f := id) hx))
  refine ⟨A,hAS,hgood,?_⟩
  have hcard : S.card ≤ Nat.choose (A.card+1) 2 :=
    (card_le_card hcover).trans (by simpa only [hull, card_sym2] using card_image_le (s := A.sym2) (f := completion))
  nlinarith [two_choose A.card]

lemma prepend_cover (S A : Finset ℕ) (hAS : A ⊆ S) (hA : Good A)
    {k : ℕ} (B : Fin k → Finset ℕ) (hcover : S\A ⊆ univ.biUnion B)
    (hB : ∀ i, B i ⊆ S\A ∧ Good (B i)) :
    ∃ C : Fin (k+1) → Finset ℕ, S ⊆ univ.biUnion C ∧ ∀ i, C i ⊆ S ∧ Good (C i) := by
  let C : Fin (k+1) → Finset ℕ := Fin.cases A B
  refine ⟨C,?_,?_⟩
  · intro x hx
    by_cases hxa : x ∈ A
    · exact mem_biUnion.mpr ⟨0,mem_univ _,by simpa [C] using hxa⟩
    · obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp (hcover (mem_sdiff.mpr ⟨hx,hxa⟩))
      exact mem_biUnion.mpr ⟨i.succ,mem_univ _,by simpa [C] using hxi⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [C] using And.intro hAS hA
    · simpa [C] using And.intro ((hB j).1.trans sdiff_subset) (hB j).2

lemma triangular_cover (k : ℕ) : ∀ S : Finset ℕ, 2*S.card ≤ k*(k+1) →
    ∃ B : Fin k → Finset ℕ, S ⊆ univ.biUnion B ∧ ∀ i, B i ⊆ S ∧ Good (B i) := by
  induction k with
  | zero =>
    intro S hS
    have hc : S.card = 0 := by omega
    have he : S = ∅ := card_eq_zero.mp hc
    subst S
    exact ⟨Fin.elim0,by simp,fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro S hS
    by_cases hsmall : 2*S.card ≤ k*(k+1)
    · obtain ⟨B,hcover,hB⟩ := ih S hsmall
      exact prepend_cover S ∅ (by simp) good_empty B (by simpa using hcover) (by simpa using hB)
    · obtain ⟨A,hAS,hA,hsize⟩ := greedy_size S
      have hlarge : k+1 ≤ A.card := by
        by_contra hnot
        have hle : A.card ≤ k := by omega
        have hmult := Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)
        omega
      have hsplit : (S\A).card + A.card = S.card := card_sdiff_add_card_eq_card hAS
      have hrem : 2*(S\A).card ≤ k*(k+1) := by nlinarith
      obtain ⟨B,hcover,hB⟩ := ih (S\A) hrem
      exact prepend_cover S A hAS hA B hcover hB

end U1Color

namespace U1ColorAverage

open Finset
open scoped BigOperators Classical

def Mono {I K : Type*} (E : Finset I) (c : I → K) : Prop :=
  ∀ x y : E, c x = c y

lemma expect_product_type {A B : Type*} [Fintype A] [Fintype B]
    (f : A × B → ℝ) : (𝔼 p, f p) = 𝔼 a, 𝔼 b, f (a,b) := by
  classical
  simpa only [univ_product_univ] using Finset.expect_product univ univ f

lemma expect_cons {K : Type*} [Fintype K] {n : ℕ}
    (f : (Fin (n+1) → K) → ℝ) :
    (𝔼 c, f c) = 𝔼 a : K, 𝔼 b : Fin n → K, f (Fin.cons a b) := by
  classical
  calc
    (𝔼 c, f c) = 𝔼 p : K × (Fin n → K), f (Fin.cons p.1 p.2) :=
      (Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n+1) => K)) _ _ (fun _ => rfl)).symm
    _ = _ := expect_product_type _

lemma expect_fun_two {K : Type*} [Fintype K] (f : K → K → ℝ) :
    (𝔼 c : Fin 2 → K, f (c 0) (c 1)) = 𝔼 a : K, 𝔼 b : K, f a b := by
  classical
  calc
    _ = 𝔼 p : K × K, f p.1 p.2 :=
      Fintype.expect_equiv (piFinTwoEquiv (fun _ : Fin 2 => K)) _ _ (fun _ => rfl)
    _ = _ := expect_product_type _

lemma expect_fun_three {K : Type*} [Fintype K] (f : K → K → K → ℝ) :
    (𝔼 c : Fin 3 → K, f (c 0) (c 1) (c 2)) =
      𝔼 a : K, 𝔼 b : K, 𝔼 c : K, f a b c := by
  classical
  rw [expect_cons]
  apply expect_congr rfl
  intro a ha
  simp only [Fin.cons_zero, Fin.cons_succ]
  exact expect_fun_two _

lemma expect_restrict {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [Nonempty K]
    (E : Finset I) (F : (E → K) → ℝ) :
    (𝔼 c : I → K, F (fun x : E => c x)) = 𝔼 c : E → K, F c := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun x : I => x ∈ E) (fun _ => K)
  calc
    _ = 𝔼 p : (E → K) × ({x : I // x ∉ E} → K), F p.1 :=
      Fintype.expect_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [expect_product_type]
      simp only [Fintype.expect_const]

lemma constant_fin_three (k : ℕ) [NeZero k] :
    (𝔼 c : Fin 3 → Fin k, if (∀ i j, c i = c j) then (1 : ℝ) else 0) =
      1/(k : ℝ)^2 := by
  classical
  have hconst (c : Fin 3 → Fin k) :
      (∀ i j, c i = c j) ↔ c 1 = c 0 ∧ c 2 = c 0 := by
    constructor
    · intro h
      exact ⟨h 1 0,h 2 0⟩
    · rintro ⟨h1,h2⟩ i j
      fin_cases i <;> fin_cases j <;> simp_all
  simp_rw [hconst]
  rw [expect_fun_three (fun a b c : Fin k => if b=a ∧ c=a then (1 : ℝ) else 0)]
  have hinner (a b : Fin k) :
      (𝔼 c : Fin k, if b=a ∧ c=a then (1 : ℝ) else 0) =
        (if b=a then (1 : ℝ) else 0)/(k : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card]
    by_cases h : b=a <;> simp [h]
  have hmiddle (a : Fin k) :
      (𝔼 b : Fin k, 𝔼 c : Fin k, if b=a ∧ c=a then (1 : ℝ) else 0) =
        (1/(k : ℝ))/(k : ℝ) := by
    simp_rw [hinner]
    calc
      _ = (𝔼 b : Fin k, if b=a then (1 : ℝ) else 0)/(k : ℝ) :=
        (Finset.expect_div univ _ _).symm
      _ = _ := by simp [Fintype.expect_eq_sum_div_card]
  simp_rw [hmiddle]
  rw [Fintype.expect_const]
  rw [div_div, pow_two]

lemma constant_card_three {I : Type*} [Fintype I] [DecidableEq I] (hI : Fintype.card I = 3)
    (k : ℕ) [NeZero k] :
    (𝔼 c : I → Fin k, if (∀ x y, c x = c y) then (1 : ℝ) else 0) =
      1/(k : ℝ)^2 := by
  classical
  let e : I ≃ Fin 3 := Fintype.equivFinOfCardEq hI
  let tr : (I → Fin k) ≃ (Fin 3 → Fin k) :=
    { toFun := fun f i => f (e.symm i)
      invFun := fun f i => f (e i)
      left_inv := by intro f; funext i; simp
      right_inv := by intro f; funext i; simp }
  calc
    _ = 𝔼 c : Fin 3 → Fin k, if (∀ x y, c x = c y) then (1 : ℝ) else 0 := by
      apply Fintype.expect_equiv tr
      intro c
      have heq : (∀ x y, c x = c y) ↔ ∀ x y, tr c x = tr c y := by
        constructor
        · intro h x y
          exact h _ _
        · intro h x y
          simpa [tr] using h (e x) (e y)
      simp only [heq]
    _ = _ := constant_fin_three k

lemma monochrome_probability {I : Type*} [Fintype I] [DecidableEq I] (E : Finset I) (hE : E.card = 3)
    (k : ℕ) [NeZero k] :
    (𝔼 c : I → Fin k, if Mono E c then (1 : ℝ) else 0) = 1/(k : ℝ)^2 := by
  classical
  have hfirst :
      (𝔼 c : I → Fin k, if Mono E c then (1 : ℝ) else 0) =
        𝔼 c : I → Fin k, if (∀ x y : E, c x = c y) then (1 : ℝ) else 0 := by
    apply expect_congr rfl
    intro c hc
    by_cases h : Mono E c
    · have h' : ∀ x y : E, c x = c y := h
      simp only [if_pos h, if_pos h']
    · have h' : ¬ ∀ x y : E, c x = c y := h
      simp only [if_neg h, if_neg h']
  calc
    _ = 𝔼 c : I → Fin k, if (∀ x y : E, c x = c y) then (1 : ℝ) else 0 := hfirst
    _ = 𝔼 c : E → Fin k, if (∀ x y, c x = c y) then (1 : ℝ) else 0 :=
      expect_restrict (I := I) (K := Fin k) E
        (fun c : E → Fin k => if (∀ x y : E, c x = c y) then (1 : ℝ) else 0)
    _ = _ := constant_card_three (I := E) (by simpa using hE) k

lemma mono_triple {I K : Type*} [DecidableEq I] (a b c : I) (f : I → K) :
    Mono {a,b,c} f ↔ f a = f b ∧ f a = f c := by
  constructor
  · intro h
    exact ⟨h ⟨a,by simp⟩ ⟨b,by simp⟩,h ⟨a,by simp⟩ ⟨c,by simp⟩⟩
  · rintro ⟨hab,hac⟩ x y
    have hx : (x : I) = a ∨ (x : I) = b ∨ (x : I) = c := by simpa only [mem_insert, mem_singleton] using x.property
    have hy : (y : I) = a ∨ (y : I) = b ∨ (y : I) = c := by simpa only [mem_insert, mem_singleton] using y.property
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> simp_all


lemma equal_three_probability {I : Type*} [Fintype I] [DecidableEq I]
    (a b c : I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (k : ℕ) [NeZero k] :
    (𝔼 f : I → Fin k, if f a = f b ∧ f a = f c then (1 : ℝ) else 0) =
      1/(k : ℝ)^2 := by
  classical
  calc
    _ = 𝔼 f : I → Fin k, if Mono {a,b,c} f then (1 : ℝ) else 0 := by
      apply expect_congr rfl
      intro f hf
      simp only [mono_triple]
    _ = _ := monochrome_probability {a,b,c} (Finset.card_triple_eq_three_iff.mpr ⟨hab,hac,hbc⟩) k

end U1ColorAverage

namespace U1Color

open Finset
open scoped BigOperators Classical
open U1ColorAverage

noncomputable def edges (S : Finset ℕ) : Finset (Finset ℕ) :=
  (S.powersetCard 3).filter (fun E => ∃ a d : ℕ, 0 < d ∧ E = {a,a+d,a+2*d})

lemma edge_subset {S E : Finset ℕ} (hE : E ∈ edges S) : E ⊆ S :=
  (mem_powersetCard.mp (mem_filter.mp hE).1).1

lemma edge_card {S E : Finset ℕ} (hE : E ∈ edges S) : E.card = 3 :=
  (mem_powersetCard.mp (mem_filter.mp hE).1).2

noncomputable def extend_color {k : ℕ} [NeZero k] (S : Finset ℕ)
    (c : S → Fin k) (x : ℕ) : Fin k :=
  if hx : x ∈ S then c ⟨x,hx⟩ else 0

lemma extend_color_apply {k : ℕ} [NeZero k] (S : Finset ℕ) (c : S → Fin k) (x : S) :
    extend_color S c x = c x := by
  simp [extend_color,x.property]

lemma edge_probability (S E : Finset ℕ) (hE : E ∈ edges S) (k : ℕ) [NeZero k] :
    (𝔼 c : S → Fin k, if Mono E (extend_color S c) then (1 : ℝ) else 0) =
      1/(k : ℝ)^2 := by
  classical
  obtain ⟨a,d,hd,hshape⟩ := (mem_filter.mp hE).2
  have haS : a ∈ S := edge_subset hE (by simp [hshape])
  have hbS : a+d ∈ S := edge_subset hE (by simp [hshape])
  have hcS : a+2*d ∈ S := edge_subset hE (by simp [hshape])
  let x : S := ⟨a,haS⟩
  let y : S := ⟨a+d,hbS⟩
  let z : S := ⟨a+2*d,hcS⟩
  have hxy : x ≠ y := by
    intro h
    have := congrArg Subtype.val h
    dsimp [x,y] at this
    omega
  have hxz : x ≠ z := by
    intro h
    have := congrArg Subtype.val h
    dsimp [x,z] at this
    omega
  have hyz : y ≠ z := by
    intro h
    have := congrArg Subtype.val h
    dsimp [y,z] at this
    omega
  have hmono (c : S → Fin k) :
      Mono E (extend_color S c) ↔ c x = c y ∧ c x = c z := by
    rw [hshape,mono_triple]
    simp only [extend_color,dif_pos haS,dif_pos hbS,dif_pos hcS]
    rfl
  calc
    _ = 𝔼 c : S → Fin k, if c x = c y ∧ c x = c z then (1 : ℝ) else 0 := by
      apply expect_congr rfl
      intro c hc
      simp only [hmono]
    _ = _ := equal_three_probability x y z hxy hxz hyz k

lemma exists_few_monochromatic (S : Finset ℕ) (k : ℕ) (hk : 0 < k)
    (hcount : 2*(edges S).card ≤ k^3*(k+1)) :
    ∃ c : ℕ → Fin k, 2*((edges S).filter (fun E => Mono E c)).card ≤ k*(k+1) := by
  classical
  haveI : NeZero k := ⟨by omega⟩
  let bad (c : S → Fin k) : Finset (Finset ℕ) :=
    (edges S).filter (fun E => Mono E (extend_color S c))
  have hcard (c : S → Fin k) :
      ((bad c).card : ℝ) = ∑ E ∈ edges S, if Mono E (extend_color S c) then (1 : ℝ) else 0 := by
    simp [bad]
  have havg : (𝔼 c : S → Fin k, ((bad c).card : ℝ)) =
      ((edges S).card : ℝ)/(k : ℝ)^2 := by
    simp_rw [hcard]
    rw [Finset.expect_sum_comm]
    calc
      _ = ∑ _E ∈ edges S, 1/(k : ℝ)^2 :=
        sum_congr rfl fun E hE => edge_probability S E hE k
      _ = _ := by simp [div_eq_mul_inv]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hbound : ((edges S).card : ℝ)/(k : ℝ)^2 ≤ (k : ℝ)*((k : ℝ)+1)/2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ)^2)).mpr
    have hcount' : (2 : ℝ)*((edges S).card : ℝ) ≤ (k : ℝ)^3*((k : ℝ)+1) := by
      exact_mod_cast hcount
    nlinarith
  obtain ⟨c,hc,hsmall⟩ := Finset.exists_le_of_expect_le
    (s := (univ : Finset (S → Fin k))) univ_nonempty (havg.le.trans hbound)
  refine ⟨extend_color S c,?_⟩
  have hr : (2 : ℝ)*((bad c).card : ℝ) ≤ (k : ℝ)*((k : ℝ)+1) := by linarith
  exact_mod_cast hr

noncomputable def pick_vertex (E : Finset ℕ) : ℕ :=
  if h : E.Nonempty then E.min' h else 0

lemma pick_vertex_mem {E : Finset ℕ} (h : E.Nonempty) : pick_vertex E ∈ E := by
  simp only [pick_vertex,dif_pos h]
  exact E.min'_mem h

lemma alteration_cover (S : Finset ℕ) (k : ℕ) (hk : 0 < k)
    (c : ℕ → Fin k) (hsmall : 2*((edges S).filter (fun E => Mono E c)).card ≤ k*(k+1)) :
    ∃ B : Fin (k+k) → Finset ℕ, S ⊆ univ.biUnion B ∧ ∀ i, B i ⊆ S ∧ Good (B i) := by
  classical
  haveI : NeZero k := ⟨by omega⟩
  let bad : Finset (Finset ℕ) := (edges S).filter (fun E => Mono E c)
  let U : Finset ℕ := bad.image pick_vertex
  have hUcard : 2*U.card ≤ k*(k+1) :=
    (Nat.mul_le_mul_left 2 (card_image_le (s := bad) (f := pick_vertex))).trans hsmall
  have hUS : U ⊆ S := by
    intro x hx
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hx
    have hEdge := (mem_filter.mp hE).1
    have hne : E.Nonempty := card_pos.mp (by rw [edge_card hEdge]; omega)
    exact edge_subset hEdge (pick_vertex_mem hne)
  let A : Fin k → Finset ℕ := fun i => S.filter (fun x => x ∉ U ∧ c x = i)
  have hAS (i : Fin k) : A i ⊆ S := filter_subset _ _
  have hAgood (i : Fin k) : Good (A i) := by
    rintro ⟨a,d,hd,h0,h1,h2⟩
    let E : Finset ℕ := {a,a+d,a+2*d}
    have hES : E ⊆ S := by
      intro x hx
      simp only [E,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hAS i h0
      · exact hAS i h1
      · exact hAS i h2
    have hEcard : E.card = 3 := by
      have h01 : a ≠ a+d := by omega
      have h02 : a ≠ a+2*d := by omega
      have h12 : a+d ≠ a+2*d := by omega
      exact Finset.card_triple_eq_three_iff.mpr ⟨h01,h02,h12⟩
    have hEdge : E ∈ edges S :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hES,hEcard⟩,a,d,hd,rfl⟩
    have hMono : Mono E c := by
      rw [show E = {a,a+d,a+2*d} from rfl,mono_triple]
      exact ⟨(mem_filter.mp h0).2.2.trans (mem_filter.mp h1).2.2.symm,
        (mem_filter.mp h0).2.2.trans (mem_filter.mp h2).2.2.symm⟩
    have hEbad : E ∈ bad := mem_filter.mpr ⟨hEdge,hMono⟩
    have hpU : pick_vertex E ∈ U := mem_image.mpr ⟨E,hEbad,rfl⟩
    have hne : E.Nonempty := card_pos.mp (by rw [hEcard]; omega)
    have hEA : E ⊆ A i := by
      intro x hx
      simp only [E,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hpmem := hEA (pick_vertex_mem hne)
    exact (mem_filter.mp hpmem).2.1 hpU
  obtain ⟨D,hDcover,hD⟩ := triangular_cover k U hUcard
  let e : Fin k ⊕ Fin k ≃ Fin (k+k) := finSumFinEquiv
  let B : Fin (k+k) → Finset ℕ := fun i => Sum.elim A D (e.symm i)
  refine ⟨B,?_,?_⟩
  · intro x hxS
    by_cases hxU : x ∈ U
    · obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp (hDcover hxU)
      exact mem_biUnion.mpr ⟨e (Sum.inr i),mem_univ _,by simpa [B] using hxi⟩
    · refine mem_biUnion.mpr ⟨e (Sum.inl (c x)),mem_univ _,?_⟩
      simpa [B,A,hxS,hxU]
  · intro i
    cases h : e.symm i with
    | inl j => simpa [B,h] using And.intro (hAS j) (hAgood j)
    | inr j => simpa [B,h] using And.intro ((hD j).1.trans hUS) (hD j).2

lemma sparse_cover (S : Finset ℕ) (k : ℕ) (hk : 0 < k)
    (hcount : 2*(edges S).card ≤ k^3*(k+1)) :
    ∃ B : Fin (k+k) → Finset ℕ, S ⊆ univ.biUnion B ∧ ∀ i, B i ⊆ S ∧ Good (B i) := by
  obtain ⟨c,hc⟩ := exists_few_monochromatic S k hk hcount
  exact alteration_cover S k hk c hc

end U1Color

namespace U1Color

lemma good_to_free (S : Finset ℕ) (hS : Good S) :
    (S : Set ℕ).IsAPOfLengthFree 3 := by
  intro T hTS hT
  exfalso
  obtain ⟨a,d,hcard,hshape⟩ := hT
  have hmem (i : ℕ) (hi : i < 3) : a+i*d ∈ S := by
    apply hTS
    rw [hshape]
    exact ⟨i,by exact_mod_cast hi,by simp⟩
  have hdpos : 0 < d := by
    by_contra hn
    have hd : d = 0 := by omega
    have hsingle : T ⊆ {a} := by
      intro x hx
      rw [hshape] at hx
      obtain ⟨i,hi,rfl⟩ := hx
      simp [hd]
    have hle := Set.encard_mono hsingle
    change ENat.card T ≤ ENat.card ({a} : Set ℕ) at hle
    rw [hcard] at hle
    norm_num at hle
  exact hS ⟨a,d,hdpos,by simpa using hmem 0 (by omega),
    by simpa using hmem 1 (by omega),by simpa using hmem 2 (by omega)⟩

end U1Color

open scoped Classical

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R1_H2_R1_H2_R3.H3 := by
  intro S k hk hcount
  obtain ⟨B,hcover,hB⟩ := U1Color.sparse_cover S k hk hcount
  exact ⟨B,hcover,fun i => ⟨(hB i).1,U1Color.good_to_free (B i) (hB i).2⟩⟩
