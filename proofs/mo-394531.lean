import OMAStatements.S_mo_394531
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Solution to mo-394531: Commutator length of the fundamental group of some grope

We answer Shijie Gu's question in the affirmative: the fundamental group `π_1(A)` of the
2-dimensional grope `A` built uniformly from punctured compact oriented genus-`3` surfaces
has a generating set `S` whose elements all have commutator length equal to `2`.

We construct a finite perfect group `H = U³ ⋊ A_5`, where `U` is the `9`-dimensional
even-weight `𝔽_2`-module on the `10` unordered pairs in `Fin 5`:
1. An explicit element `z ∈ U³ ⋊ {1}` is nontrivial and not a single commutator in `H`
   (ruled out on every abelian `K ≤ A_5` by odd orbit size when `|K|` is odd and by the
   invariant star of the unique fixed point of a Cauchy involution when `|K|` is even).
2. Every element of `U³` is a product of `2` commutators and every element of `A_5` is a
   single commutator, so every element of `H` is a product of `3` commutators; hence any
   stage-`n` assignment `StageHandle n → H` extends to a homomorphism `π_1(A) →* H`.
3. Each handle generator `g = [x_0, x_1][x_2, x_3][x_4, x_5]` factors via a universal
   group identity as `s_1 (s_2 s_3)`, where each `s_i` is a product of `2` commutators
   mapping to `z` under a suitable stage-`(n + 1)` homomorphism `π_1(A) →* H`, so each
   `s_i` has commutator length `2`.
-/

namespace Mo394531Proof

open OMA.S_mo_394531
open scoped commutatorElement

/-! ### Section 1: The `10`-element `A_5`-set `Pair5` of `2`-subsets of `Fin 5` -/

abbrev A5 : Type := alternatingGroup (Fin 5)

abbrev Pair5 : Type := {s : Finset (Fin 5) // s.card = 2}

def mkPair (a b : Fin 5) (h : a ≠ b) : Pair5 :=
  ⟨{a, b}, Finset.card_pair h⟩

lemma mkPair_comm (a b : Fin 5) (h : a ≠ b) : mkPair a b h = mkPair b a h.symm :=
  Subtype.ext (Finset.pair_comm a b)

lemma mkPair_eq_iff {a b c d : Fin 5} (hab : a ≠ b) (hcd : c ≠ d) :
    mkPair a b hab = mkPair c d hcd ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have hset : ({a, b} : Finset (Fin 5)) = {c, d} := congrArg Subtype.val h
    have ha : a ∈ ({c, d} : Finset (Fin 5)) := hset ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ ({c, d} : Finset (Fin 5)) :=
      hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact mkPair_comm a b hab

def actPair (σ : Equiv.Perm (Fin 5)) (p : Pair5) : Pair5 :=
  ⟨p.1.map σ.toEmbedding, (Finset.card_map σ.toEmbedding).trans p.2⟩

lemma actPair_one (p : Pair5) : actPair 1 p = p := by
  apply Subtype.ext
  ext x
  simp only [actPair, Finset.mem_map_equiv]
  rfl

lemma actPair_mul (σ τ : Equiv.Perm (Fin 5)) (p : Pair5) :
    actPair (σ * τ) p = actPair σ (actPair τ p) := by
  apply Subtype.ext
  ext x
  simp only [actPair, Finset.mem_map_equiv]
  rfl

lemma actPair_mkPair (σ : Equiv.Perm (Fin 5)) (a b : Fin 5) (h : a ≠ b) :
    actPair σ (mkPair a b h) = mkPair (σ a) (σ b) (σ.injective.ne h) := by
  apply Subtype.ext
  ext x
  simp [actPair, mkPair]

lemma actPair_bijective (σ : Equiv.Perm (Fin 5)) : Function.Bijective (actPair σ) :=
  ⟨fun p q h => by
    have := congrArg (actPair σ⁻¹) h
    rwa [← actPair_mul, ← actPair_mul, inv_mul_cancel, actPair_one, actPair_one] at this,
   fun p => ⟨actPair σ⁻¹ p, by rw [← actPair_mul, mul_inv_cancel, actPair_one]⟩⟩

lemma ne_add_one (k : Fin 5) : k ≠ k + 1 := by
  fin_cases k <;> intro h <;> cases h

lemma ne_add_two (k : Fin 5) : k ≠ k + 2 := by
  fin_cases k <;> intro h <;> cases h

def adjPair (k : Fin 5) : Pair5 := mkPair k (k + 1) (ne_add_one k)

def diagPair (k : Fin 5) : Pair5 := mkPair k (k + 2) (ne_add_two k)

def pairMap : Fin 5 ⊕ Fin 5 → Pair5
  | Sum.inl k => adjPair k
  | Sum.inr k => diagPair k

lemma pairMap_bijective : Function.Bijective pairMap := by
  constructor
  · intro x y h
    rcases x with i | i <;> rcases y with j | j
    · dsimp [pairMap, adjPair] at h
      rw [mkPair_eq_iff] at h
      rcases h with ⟨rfl, _⟩ | ⟨rfl, h2⟩
      · rfl
      · exfalso; fin_cases j <;> cases h2
    · exfalso
      dsimp [pairMap, adjPair, diagPair] at h
      rw [mkPair_eq_iff] at h
      fin_cases i <;> fin_cases j <;> simp at h
    · exfalso
      dsimp [pairMap, adjPair, diagPair] at h
      rw [mkPair_eq_iff] at h
      fin_cases i <;> fin_cases j <;> simp at h
    · dsimp [pairMap, diagPair] at h
      rw [mkPair_eq_iff] at h
      rcases h with ⟨rfl, _⟩ | ⟨rfl, h2⟩
      · rfl
      · exfalso; fin_cases j <;> cases h2
  · intro p
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp p.2
    have hp : p = mkPair a b hab := Subtype.ext hset
    rw [hp]
    have hd : b - a = 1 ∨ b - a = 2 ∨ b - a = 3 ∨ b - a = 4 := by
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      generalize b - a = d at hne ⊢
      fin_cases d
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hd with h1 | h2 | h3 | h4
    · refine ⟨Sum.inl a, ?_⟩
      dsimp [pairMap, adjPair]
      have hb : b = a + 1 := by rw [← h1]; abel
      simp_rw [hb]
    · refine ⟨Sum.inr a, ?_⟩
      dsimp [pairMap, diagPair]
      have hb : b = a + 2 := by rw [← h2]; abel
      simp_rw [hb]
    · refine ⟨Sum.inr b, ?_⟩
      dsimp [pairMap, diagPair]
      have ha : a = b + 2 := by
        have h23 : (2 : Fin 5) + 3 = 0 := rfl
        calc a = b - (b - a) := by abel
          _ = b - 3 := by rw [h3]
          _ = b + 2 := by
            apply add_right_cancel (b := (3 : Fin 5))
            rw [sub_add_cancel, add_assoc, h23, add_zero]
      simp_rw [ha]; exact mkPair_comm _ _ _
    · refine ⟨Sum.inl b, ?_⟩
      dsimp [pairMap, adjPair]
      have ha : a = b + 1 := by
        have h14 : (1 : Fin 5) + 4 = 0 := rfl
        calc a = b - (b - a) := by abel
          _ = b - 4 := by rw [h4]
          _ = b + 1 := by
            apply add_right_cancel (b := (4 : Fin 5))
            rw [sub_add_cancel, add_assoc, h14, add_zero]
      simp_rw [ha]; exact mkPair_comm _ _ _

noncomputable def pairEquiv : Fin 5 ⊕ Fin 5 ≃ Pair5 :=
  Equiv.ofBijective pairMap pairMap_bijective

lemma sum_pair5 (f : Pair5 → ZMod 2) :
    (∑ p : Pair5, f p) = (∑ k : Fin 5, f (adjPair k)) + (∑ k : Fin 5, f (diagPair k)) := by
  rw [← Equiv.sum_comp pairEquiv f, Fintype.sum_sum_type]
  rfl

lemma zmod2_two : (2 : ZMod 2) = 0 := rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  have : a + a = 2 * a := (two_mul a).symm
  rw [this, zmod2_two, zero_mul]

lemma zmod2_neg (a : ZMod 2) : -a = a := by
  apply add_left_cancel (a := a)
  rw [add_neg_cancel, zmod2_add_self]

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Section 2: The finite perfect group `H = U³ ⋊ A_5` -/

def evenSubgroup : AddSubgroup (Pair5 → ZMod 2) where
  carrier := {f | (∑ p : Pair5, f p) = 0}
  zero_mem' := Finset.sum_const_zero
  add_mem' {u v} hu hv := by
    change (∑ p, (u p + v p)) = 0; rw [Finset.sum_add_distrib, hu, hv, add_zero]
  neg_mem' {u} hu := by
    change (∑ p, -u p) = 0; rw [Finset.sum_neg_distrib, hu, neg_zero]

abbrev EvenVec : Type := evenSubgroup

def actEven (g : A5) (u : EvenVec) : EvenVec :=
  ⟨fun p => u.1 (actPair g⁻¹.1 p), by
    have heq := Equiv.sum_comp (Equiv.ofBijective _ (actPair_bijective g⁻¹.1)) u.1
    exact heq.trans u.2⟩

lemma actEven_one (u : EvenVec) : actEven 1 u = u := by
  apply Subtype.ext; funext p; simp [actEven, actPair_one]

lemma actEven_mul (g h : A5) (u : EvenVec) : actEven (g * h) u = actEven g (actEven h u) := by
  apply Subtype.ext; funext p
  change u.1 (actPair (h⁻¹.1 * g⁻¹.1) p) = u.1 (actPair h⁻¹.1 (actPair g⁻¹.1 p))
  rw [actPair_mul]

lemma actEven_add (g : A5) (u v : EvenVec) : actEven g (u + v) = actEven g u + actEven g v :=
  rfl

lemma actEven_zero (g : A5) : actEven g 0 = 0 := rfl

lemma actEven_neg (g : A5) (u : EvenVec) : actEven g (-u) = -actEven g u := rfl

abbrev Vec3 : Type := Fin 3 → EvenVec

def actVec (g : A5) (v : Vec3) : Vec3 := fun j => actEven g (v j)

lemma actVec_one (v : Vec3) : actVec 1 v = v := funext fun j => actEven_one (v j)

lemma actVec_mul (g h : A5) (v : Vec3) : actVec (g * h) v = actVec g (actVec h v) :=
  funext fun j => actEven_mul g h (v j)

lemma actVec_add (g : A5) (u v : Vec3) : actVec g (u + v) = actVec g u + actVec g v :=
  funext fun j => actEven_add g (u j) (v j)

lemma actVec_zero (g : A5) : actVec g 0 = 0 := funext fun _ => actEven_zero g

lemma actVec_neg (g : A5) (v : Vec3) : actVec g (-v) = -actVec g v :=
  funext fun j => actEven_neg g (v j)

structure TargetGroup where
  vec : Vec3
  perm : A5

instance : Group TargetGroup where
  one := ⟨0, 1⟩
  mul x y := ⟨x.vec + actVec x.perm y.vec, x.perm * y.perm⟩
  inv x := ⟨-actVec x.perm⁻¹ x.vec, x.perm⁻¹⟩
  mul_assoc x y z := by
    rcases x with ⟨u, f⟩; rcases y with ⟨v, g⟩; rcases z with ⟨w, h⟩
    change TargetGroup.mk ((u + actVec f v) + actVec (f * g) w) ((f * g) * h) =
      TargetGroup.mk (u + actVec f (v + actVec g w)) (f * (g * h))
    rw [actVec_add, actVec_mul, add_assoc, mul_assoc]
  one_mul x := by
    rcases x with ⟨v, g⟩
    change TargetGroup.mk (0 + actVec 1 v) (1 * g) = ⟨v, g⟩
    rw [actVec_one, zero_add, one_mul]
  mul_one x := by
    rcases x with ⟨v, g⟩
    change TargetGroup.mk (v + actVec g 0) (g * 1) = ⟨v, g⟩
    rw [actVec_zero, add_zero, mul_one]
  inv_mul_cancel x := by
    rcases x with ⟨v, g⟩
    change TargetGroup.mk (-actVec g⁻¹ v + actVec g⁻¹ v) (g⁻¹ * g) = ⟨0, 1⟩
    rw [neg_add_cancel, inv_mul_cancel]

lemma target_mul (v w : Vec3) (g h : A5) :
    (⟨v, g⟩ : TargetGroup) * ⟨w, h⟩ = ⟨v + actVec g w, g * h⟩ := rfl

lemma target_inv (v : Vec3) (g : A5) :
    (⟨v, g⟩ : TargetGroup)⁻¹ = ⟨-actVec g⁻¹ v, g⁻¹⟩ := rfl

lemma target_one : (1 : TargetGroup) = ⟨0, 1⟩ := rfl

lemma comm_pure_perm (p q : A5) :
    ⁅(⟨0, p⟩ : TargetGroup), (⟨0, q⟩ : TargetGroup)⁆ = ⟨0, ⁅p, q⁆⟩ := by
  simp [commutatorElement_def, target_mul, target_inv, actVec_zero]

lemma comm_vec_perm (u : Vec3) (c : A5) :
    ⁅(⟨u, 1⟩ : TargetGroup), (⟨0, c⟩ : TargetGroup)⁆ = ⟨u - actVec c u, 1⟩ := by
  simp [commutatorElement_def, target_mul, target_inv, actVec_one, actVec_zero, actVec_neg,
    sub_eq_add_neg]

lemma sum_invariant_eq {f : Pair5 → ZMod 2} {O : Finset Pair5} {σ : Equiv.Perm (Fin 5)}
    (hO : ∀ p ∈ O, actPair σ p ∈ O) :
    (∑ p ∈ O, f (actPair σ p)) = ∑ p ∈ O, f p := by
  refine Finset.sum_bij (fun p _ => actPair σ p) hO
    (fun _ _ _ _ h => (actPair_bijective σ).1 h) (fun q hq => ?_) (fun _ _ => rfl)
  let g : O → O := fun x => ⟨actPair σ x.1, hO x.1 x.2⟩
  have hginj : Function.Injective g := fun x y h =>
    Subtype.ext ((actPair_bijective σ).1 (congrArg Subtype.val h))
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hginj ⟨q, hq⟩
  exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

lemma comm_eq_pure_vec_orbit_sum {v : Vec3} {x y : TargetGroup}
    (hc : (⟨v, 1⟩ : TargetGroup) = ⁅x, y⁆) :
    x.perm * y.perm = y.perm * x.perm ∧
      ∀ (j : Fin 3) (O : Finset Pair5),
        (∀ p ∈ O, actPair x.perm⁻¹.1 p ∈ O) →
        (∀ p ∈ O, actPair y.perm⁻¹.1 p ∈ O) →
        (∑ p ∈ O, (v j).1 p) = 0 := by
  rcases x with ⟨vx, g⟩
  rcases y with ⟨vy, h⟩
  simp only [commutatorElement_def, target_mul, target_inv, actVec_neg,
    actVec_mul, TargetGroup.mk.injEq] at hc
  rcases hc with ⟨hv, hgh⟩
  have hcomm : g * h = h * g := by
    have h1 := congrArg (· * (h * g)) hgh.symm
    simpa [mul_assoc] using h1
  refine ⟨hcomm, fun j O hgO hhO => ?_⟩
  simp only [← actVec_mul] at hv
  have hconj1 : g * (h * g⁻¹) = h := by rw [← mul_assoc, hcomm, mul_inv_cancel_right]
  have hconj2 : g * (h * (g⁻¹ * h⁻¹)) = 1 := by
    rw [← mul_assoc, hcomm, mul_assoc h g, mul_inv_cancel_left, mul_inv_cancel]
  rw [hconj1, hconj2, actVec_one] at hv
  have hvj : (v j).1 = (vx j).1 + (actEven g (vy j)).1 +
      -(actEven h (vx j)).1 + -(vy j).1 := congrArg (fun z : Vec3 => (z j).1) hv
  rw [hvj]
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have sg : (∑ p ∈ O, (actEven g (vy j)).1 p) = ∑ p ∈ O, (vy j).1 p :=
    sum_invariant_eq hgO
  have sh : (∑ p ∈ O, (actEven h (vx j)).1 p) = ∑ p ∈ O, (vx j).1 p :=
    sum_invariant_eq hhO
  rw [sg, sh]
  abel

/-! ### Section 3: An explicit element `zElem : TargetGroup` that is not a single commutator -/

def allOnesEven : EvenVec :=
  ⟨fun _ => 1, by
    change (∑ _ : Pair5, (1 : ZMod 2)) = 0
    rw [sum_pair5]
    have h5 : (5 : ZMod 2) = 1 := rfl
    simp [h5, zmod2_add_self]⟩

def twoPairEven (p q : Pair5) : EvenVec :=
  ⟨fun r => (if r = p then 1 else 0) + (if r = q then 1 else 0), by
    change (∑ r : Pair5, ((if r = p then (1 : ZMod 2) else 0) + (if r = q then 1 else 0))) = 0
    simp [Finset.sum_add_distrib, zmod2_add_self]⟩

def zVec : Vec3
  | 0 => allOnesEven
  | 1 => twoPairEven (mkPair 0 1 (by omega)) (mkPair 2 3 (by omega))
  | 2 => twoPairEven (mkPair 0 4 (by omega)) (mkPair 1 2 (by omega))

def zElem : TargetGroup := ⟨zVec, 1⟩

lemma zElem_ne_one : zElem ≠ 1 := by
  intro h
  have hc : (zVec 0).1 (adjPair 0) = 0 :=
    congrArg (fun x : TargetGroup => (x.vec 0).1 (adjPair 0)) h
  exact one_ne_zero hc

/-- Any involution in `A_5` is a double transposition, hence has a unique fixed point. -/
lemma a5_involution_unique_fixed (t : A5) (ht2 : t * t = 1) (ht1 : t ≠ 1) :
    ∃ i₀ : Fin 5, ∀ x : Fin 5, t.1 x = x ↔ x = i₀ := by
  have hσ2 : ∀ x : Fin 5, t.1 (t.1 x) = x := fun x =>
    congrArg (fun g : A5 => g.1 x) ht2
  have hmove : ∃ a : Fin 5, t.1 a ≠ a := by
    by_contra hall
    push Not at hall
    exact ht1 (Subtype.ext (Equiv.ext hall))
  obtain ⟨a, ha⟩ := hmove
  let b : Fin 5 := t.1 a
  have hab : a ≠ b := ha.symm
  have htb : t.1 b = a := hσ2 a
  have hmove2 : ∃ c : Fin 5, c ≠ a ∧ c ≠ b ∧ t.1 c ≠ c := by
    by_contra hall
    push Not at hall
    have hswap : t.1 = Equiv.swap a b := by
      ext x
      by_cases hxa : x = a
      · subst hxa; simp [b]
      · by_cases hxb : x = b
        · subst hxb; rw [htb, Equiv.swap_apply_right]
        · rw [hall x hxa hxb, Equiv.swap_apply_of_ne_of_ne hxa hxb]
    have hsign : Equiv.Perm.sign t.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp t.2
    rw [hswap, Equiv.Perm.sign_swap hab] at hsign
    exact absurd hsign (by norm_num)
  obtain ⟨c, hca, hcb, hc⟩ := hmove2
  let d : Fin 5 := t.1 c
  have hda : d ≠ a := fun h => hcb (by rw [← hσ2 c]; exact congrArg t.1 h)
  have hdb : d ≠ b := fun h => hca (t.1.injective h)
  have hdc : d ≠ c := hc
  let S : Finset (Fin 5) := {a, b, c, d}
  have hScard : S.card = 4 := by
    simp [S, hab, hca.symm, hcb.symm, hda.symm, hdb.symm, hdc.symm]
  have hcompl : Sᶜ.card = 1 := by
    have htot := Finset.card_add_card_compl S
    have h5 : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcompl
  have hi₀_not : i₀ ∉ S := Finset.mem_compl.mp (hi₀ ▸ Finset.mem_singleton_self i₀)
  have hti₀_not : t.1 i₀ ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi₀_not ⊢
    rintro (h | h | h | h)
    · apply hi₀_not; right; left; rw [← hσ2 i₀, h]
    · apply hi₀_not; left; rw [← hσ2 i₀, h, htb]
    · apply hi₀_not; right; right; right; rw [← hσ2 i₀, h]
    · apply hi₀_not; right; right; left; rw [← hσ2 i₀, h]; exact hσ2 c
  have mem_of_not : ∀ x : Fin 5, x ∉ S → x = i₀ := fun x hx => by
    have hxc : x ∈ Sᶜ := Finset.mem_compl.mpr hx
    rw [hi₀] at hxc
    exact Finset.mem_singleton.mp hxc
  have hti₀ : t.1 i₀ = i₀ := mem_of_not _ hti₀_not
  refine ⟨i₀, fun x => ⟨fun hx => ?_, fun hx => hx ▸ hti₀⟩⟩
  refine mem_of_not x ?_
  simp only [S, Finset.mem_insert, Finset.mem_singleton]
  rintro (rfl | rfl | rfl | rfl)
  · exact ha hx
  · exact hab (hx.symm.trans htb).symm
  · exact hc hx
  · exact hc (by rw [← hσ2 c]; exact congrArg t.1 hx)

lemma sum_star_twoPair (i₀ : Fin 5) (p q : Pair5)
    (hp : i₀ ∈ p.1) (hq : i₀ ∉ q.1) :
    (∑ r ∈ Finset.univ.filter (fun r : Pair5 => i₀ ∈ r.1),
      (twoPairEven p q).1 r) = 1 := by
  dsimp [twoPairEven]
  rw [Finset.sum_add_distrib]
  have hp_mem : p ∈ Finset.univ.filter (fun r : Pair5 => i₀ ∈ r.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
  have hq_not : q ∉ Finset.univ.filter (fun r : Pair5 => i₀ ∈ r.1) :=
    fun h => hq (Finset.mem_filter.mp h).2
  simp [hp_mem, hq_not]

lemma zElem_not_comm (x y : TargetGroup) : zElem ≠ ⁅x, y⁆ := by
  classical
  intro hc
  obtain ⟨hcomm, horb⟩ := comm_eq_pure_vec_orbit_sum hc
  let g : A5 := x.perm
  let h : A5 := y.perm
  let K : Subgroup A5 := Subgroup.closure ({g, h} : Set A5)
  have hKcomm : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a := by
    have hgen : ∀ u ∈ ({g, h} : Set A5), ∀ b ∈ K, u * b = b * u := by
      intro u hu b hb
      refine Subgroup.closure_induction (fun v hv => ?_) (by simp)
        (fun v₁ v₂ _ _ h1 h2 => by rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc])
        (fun v _ hv => by
          calc u * v⁻¹ = v⁻¹ * (v * u) * v⁻¹ := by group
            _ = v⁻¹ * (u * v) * v⁻¹ := by rw [hv]
            _ = v⁻¹ * u := by group) hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · exact hcomm
      · exact hcomm.symm
      · rfl
    intro a ha b hb
    exact Subgroup.closure_induction (fun u hu => hgen u hu b hb) (by simp)
      (fun u₁ u₂ _ _ h1 h2 => by rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc])
      (fun u _ hu => by
        calc u⁻¹ * b = u⁻¹ * (b * u) * u⁻¹ := by group
          _ = u⁻¹ * (u * b) * u⁻¹ := by rw [← hu]
          _ = b * u⁻¹ := by group) ha
  have hgK : g⁻¹ ∈ K := K.inv_mem (Subgroup.subset_closure (Set.mem_insert g {h}))
  have hhK : h⁻¹ ∈ K := K.inv_mem (Subgroup.subset_closure (Set.mem_insert_of_mem g rfl))
  by_cases hodd : Odd (Fintype.card K)
  · -- Odd-order case: the `K`-orbit of `adjPair 0` has odd size, killed by `zVec 0`.
    let actK : MulAction K Pair5 :=
      { smul := fun k p => actPair k.1.1 p
        one_smul := actPair_one
        mul_smul := fun k₁ k₂ p => actPair_mul k₁.1.1 k₂.1.1 p }
    let O : Finset Pair5 := Finset.univ.image (fun k : K => actPair k.1.1 (adjPair 0))
    have hO_inv : ∀ k : K, ∀ p ∈ O, actPair k.1.1 p ∈ O := by
      intro k p hp
      obtain ⟨k', _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_image.mpr ⟨k * k', Finset.mem_univ _, actPair_mul k.1.1 k'.1.1 (adjPair 0)⟩
    have hsum0 := horb 0 O (hO_inv ⟨g⁻¹, hgK⟩) (hO_inv ⟨h⁻¹, hhK⟩)
    have hO_dvd : O.card ∣ Fintype.card K := by
      let _ : MulAction K Pair5 := actK
      have hset : O = (MulAction.orbit K (adjPair 0)).toFinset := by
        ext p
        simp only [O, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_toFinset,
          MulAction.mem_orbit_iff]
        constructor
        · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
        · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
      have hcard_eq : O.card = Fintype.card (MulAction.orbit K (adjPair 0)) := by
        rw [hset, Set.toFinset_card]
      have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group K (adjPair 0)
      exact ⟨_, by rw [hcard_eq]; exact hmul.symm⟩
    obtain ⟨m, hm⟩ := hodd
    have hO_odd : Odd O.card := Odd.of_dvd_nat ⟨m, hm⟩ hO_dvd
    obtain ⟨r, hr⟩ := hO_odd
    have hsum1 : (∑ p ∈ O, (zVec 0).1 p) = 1 := by
      change (∑ _ ∈ O, (1 : ZMod 2)) = 1
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hr, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one, zmod2_two, zero_mul, zero_add]
    exact one_ne_zero (hsum1.symm.trans hsum0)
  · -- Even-order case: Cauchy gives an involution `t ∈ K` with unique fixed point `i₀`,
    -- fixed by all of `K`, killed by `zVec 1` (`i₀ ≤ 3`) or `zVec 2` (`i₀ = 4`).
    have heven : 2 ∣ Fintype.card K := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨t, ht_ord⟩ := exists_prime_orderOf_dvd_card 2 heven
    have ht2 : t.1 * t.1 = 1 := by
      have := congrArg Subtype.val (pow_orderOf_eq_one t)
      rwa [ht_ord, sq] at this
    have ht1 : t.1 ≠ 1 := by
      intro h1
      have : t = 1 := Subtype.ext h1
      rw [this, orderOf_one] at ht_ord
      omega
    obtain ⟨i₀, hi₀⟩ := a5_involution_unique_fixed t.1 ht2 ht1
    have hfix : ∀ k ∈ K, k.1 i₀ = i₀ := by
      intro k hk
      apply (hi₀ (k.1 i₀)).mp
      have hkt : t.1.1 (k.1 i₀) = k.1 (t.1.1 i₀) :=
        congrArg (fun u : A5 => u.1 i₀) (hKcomm t.1 t.2 k hk)
      rw [hkt, (hi₀ i₀).mpr rfl]
    let S₀ : Finset Pair5 := Finset.univ.filter (fun r : Pair5 => i₀ ∈ r.1)
    have hS₀_inv : ∀ k ∈ K, ∀ p ∈ S₀, actPair k.1 p ∈ S₀ := by
      intro k hk p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change i₀ ∈ p.1.map k.1.toEmbedding
      rw [Finset.mem_map]
      exact ⟨i₀, (Finset.mem_filter.mp hp).2, hfix k hk⟩
    have h1 := horb 1 S₀ (hS₀_inv g⁻¹ hgK) (hS₀_inv h⁻¹ hhK)
    have h2 := horb 2 S₀ (hS₀_inv g⁻¹ hgK) (hS₀_inv h⁻¹ hhK)
    fin_cases i₀
    · have hs : (∑ r ∈ S₀, (zVec 1).1 r) = 1 :=
        sum_star_twoPair 0 _ _ (by simp [mkPair]) (by simp [mkPair])
      exact one_ne_zero (hs.symm.trans h1)
    · have hs : (∑ r ∈ S₀, (zVec 1).1 r) = 1 :=
        sum_star_twoPair 1 _ _ (by simp [mkPair]) (by simp [mkPair])
      exact one_ne_zero (hs.symm.trans h1)
    · have hs : (∑ r ∈ S₀, (zVec 1).1 r) = 1 := by
        have hsym : (zVec 1).1 =
            (twoPairEven (mkPair 2 3 (by omega)) (mkPair 0 1 (by omega))).1 := by
          funext r; dsimp [zVec, twoPairEven]; exact add_comm _ _
        simp_rw [hsym]
        exact sum_star_twoPair 2 _ _ (by simp [mkPair]) (by simp [mkPair])
      exact one_ne_zero (hs.symm.trans h1)
    · have hs : (∑ r ∈ S₀, (zVec 1).1 r) = 1 := by
        have hsym : (zVec 1).1 =
            (twoPairEven (mkPair 2 3 (by omega)) (mkPair 0 1 (by omega))).1 := by
          funext r; dsimp [zVec, twoPairEven]; exact add_comm _ _
        simp_rw [hsym]
        exact sum_star_twoPair 3 _ _ (by simp [mkPair]) (by simp [mkPair])
      exact one_ne_zero (hs.symm.trans h1)
    · have hs : (∑ r ∈ S₀, (zVec 2).1 r) = 1 :=
        sum_star_twoPair 4 _ _ (by simp [mkPair]) (by simp [mkPair])
      exact one_ne_zero (hs.symm.trans h2)

/-! ### Section 4: Every element of `TargetGroup` is a product of `3` commutators -/

lemma a5_inv_apply {g : A5} {x y : Fin 5} (h : g.1 x = y) : g.1.symm y = x :=
  g.1.injective ((g.1.apply_symm_apply y).trans h.symm)

lemma a5_eq_comm_of_apply {k p q : A5}
    (h : ∀ r : Fin 5, k.1 r = p.1 (q.1 (p.1.symm (q.1.symm r)))) : k = ⁅p, q⁆ :=
  Subtype.ext (Equiv.ext h)

def mkThreeCycle (a b c : Fin 5) (hab : a ≠ b) (hbc : b ≠ c) : A5 :=
  ⟨Equiv.swap a b * Equiv.swap b c, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc]
    norm_num⟩

lemma mkThreeCycle_apply {a b c d e : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) :
    let σ := (mkThreeCycle a b c hab hbc).1
    σ a = b ∧ σ b = c ∧ σ c = a ∧ σ d = d ∧ σ e = e := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change Equiv.swap a b (Equiv.swap b c a) = b
    rw [Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
  · change Equiv.swap a b (Equiv.swap b c b) = c
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · change Equiv.swap a b (Equiv.swap b c c) = a
    rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
  · change Equiv.swap a b (Equiv.swap b c d) = d
    rw [Equiv.swap_apply_of_ne_of_ne hbd.symm hcd.symm,
      Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
  · change Equiv.swap a b (Equiv.swap b c e) = e
    rw [Equiv.swap_apply_of_ne_of_ne hbe.symm hce.symm,
      Equiv.swap_apply_of_ne_of_ne hae.symm hbe.symm]

def mkDoubleSwap (a b c d : Fin 5) (hab : a ≠ b) (hcd : c ≠ d) : A5 :=
  ⟨Equiv.swap a b * Equiv.swap c d, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]
    norm_num⟩

lemma mkDoubleSwap_apply {a b c d e : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    let σ := (mkDoubleSwap a b c d hab hcd).1
    σ a = b ∧ σ b = a ∧ σ c = d ∧ σ d = c ∧ σ e = e := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change Equiv.swap a b (Equiv.swap c d a) = b
    rw [Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left]
  · change Equiv.swap a b (Equiv.swap c d b) = a
    rw [Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_right]
  · change Equiv.swap a b (Equiv.swap c d c) = d
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
  · change Equiv.swap a b (Equiv.swap c d d) = c
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · change Equiv.swap a b (Equiv.swap c d e) = e
    rw [Equiv.swap_apply_of_ne_of_ne hce.symm hde.symm,
      Equiv.swap_apply_of_ne_of_ne hae.symm hbe.symm]

def mkFiveCycle (a b c d e : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) : A5 :=
  ⟨Equiv.swap a e * Equiv.swap a d * Equiv.swap a c * Equiv.swap a b, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_mul,
      Equiv.Perm.sign_swap hae, Equiv.Perm.sign_swap had,
      Equiv.Perm.sign_swap hac, Equiv.Perm.sign_swap hab]
    norm_num⟩

lemma mkFiveCycle_apply {a b c d e : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    let σ := (mkFiveCycle a b c d e hab hac had hae).1
    σ a = b ∧ σ b = c ∧ σ c = d ∧ σ d = e ∧ σ e = a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change Equiv.swap a e (Equiv.swap a d (Equiv.swap a c (Equiv.swap a b a))) = b
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.symm hbc,
      Equiv.swap_apply_of_ne_of_ne hab.symm hbd, Equiv.swap_apply_of_ne_of_ne hab.symm hbe]
  · change Equiv.swap a e (Equiv.swap a d (Equiv.swap a c (Equiv.swap a b b))) = c
    rw [Equiv.swap_apply_right, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hac.symm hcd, Equiv.swap_apply_of_ne_of_ne hac.symm hce]
  · change Equiv.swap a e (Equiv.swap a d (Equiv.swap a c (Equiv.swap a b c))) = d
    rw [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_right,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hde]
  · change Equiv.swap a e (Equiv.swap a d (Equiv.swap a c (Equiv.swap a b d))) = e
    rw [Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm,
      Equiv.swap_apply_of_ne_of_ne had.symm hcd.symm,
      Equiv.swap_apply_right, Equiv.swap_apply_left]
  · change Equiv.swap a e (Equiv.swap a d (Equiv.swap a c (Equiv.swap a b e))) = a
    rw [Equiv.swap_apply_of_ne_of_ne hae.symm hbe.symm,
      Equiv.swap_apply_of_ne_of_ne hae.symm hce.symm,
      Equiv.swap_apply_of_ne_of_ne hae.symm hde.symm, Equiv.swap_apply_right]

def cyc1 : A5 :=
  mkFiveCycle 0 1 2 3 4 (by omega) (by omega) (by omega) (by omega)

def cyc2 : A5 :=
  mkFiveCycle 0 1 3 4 2 (by omega) (by omega) (by omega) (by omega)

lemma cyc1_val (k : Fin 5) : cyc1.1 k = k + 1 := by
  have h := mkFiveCycle_apply (a := 0) (b := 1) (c := 2) (d := 3) (e := 4)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  fin_cases k
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

lemma cyc1_inv_val (k : Fin 5) : cyc1⁻¹.1 k = k - 1 :=
  a5_inv_apply ((cyc1_val (k - 1)).trans (sub_add_cancel k 1))

lemma actPair_cyc1_inv_adj (k : Fin 5) : actPair cyc1⁻¹.1 (adjPair k) = adjPair (k - 1) := by
  simp only [adjPair, actPair_mkPair, cyc1_inv_val]
  congr 1; abel

lemma actPair_cyc1_inv_diag (k : Fin 5) : actPair cyc1⁻¹.1 (diagPair k) = diagPair (k - 1) := by
  simp only [diagPair, actPair_mkPair, cyc1_inv_val]
  congr 1; abel

def partialSum5 (f : Fin 5 → ZMod 2) : Fin 5 → ZMod 2
  | 0 => f 0
  | 1 => f 0 + f 1
  | 2 => f 0 + f 1 + f 2
  | 3 => f 0 + f 1 + f 2 + f 3
  | 4 => 0

lemma partialSum5_diff {f : Fin 5 → ZMod 2} (hf : (∑ k : Fin 5, f k) = 0) (k : Fin 5) :
    partialSum5 f k - partialSum5 f (k - 1) = f k := by
  have hsum : f 0 + f 1 + f 2 + f 3 + f 4 = 0 := by
    simpa [Fin.sum_univ_five, add_assoc] using hf
  fin_cases k
  · change f 0 - 0 = f 0; ring
  · change (f 0 + f 1) - f 0 = f 1; ring
  · change (f 0 + f 1 + f 2) - (f 0 + f 1) = f 2; ring
  · change (f 0 + f 1 + f 2 + f 3) - (f 0 + f 1 + f 2) = f 3; ring
  · change 0 - (f 0 + f 1 + f 2 + f 3) = f 4
    rw [zero_sub, zmod2_neg]
    apply add_right_cancel (b := f 4)
    rw [hsum, zmod2_add_self]

lemma even_in_im_cyc1 {a : EvenVec} (hadj : (∑ k : Fin 5, a.1 (adjPair k)) = 0) :
    ∃ u : EvenVec, u - actEven cyc1 u = a := by
  have hdiag : (∑ k : Fin 5, a.1 (diagPair k)) = 0 := by
    have htot : (∑ p : Pair5, a.1 p) = 0 := a.2
    rw [sum_pair5, hadj, zero_add] at htot
    exact htot
  let raw : Fin 5 ⊕ Fin 5 → ZMod 2
    | Sum.inl k => partialSum5 (fun i => a.1 (adjPair i)) k
    | Sum.inr k => partialSum5 (fun i => a.1 (diagPair i)) k
  let u₀ : Pair5 → ZMod 2 := fun p => raw (pairEquiv.symm p)
  have hu₀_adj : ∀ k, u₀ (adjPair k) = partialSum5 (fun i => a.1 (adjPair i)) k := fun k => by
    change raw (pairEquiv.symm (pairEquiv (Sum.inl k))) = _
    rw [Equiv.symm_apply_apply]
  have hu₀_diag : ∀ k, u₀ (diagPair k) = partialSum5 (fun i => a.1 (diagPair i)) k := fun k => by
    change raw (pairEquiv.symm (pairEquiv (Sum.inr k))) = _
    rw [Equiv.symm_apply_apply]
  have hu₀_diff : ∀ p : Pair5, u₀ p - u₀ (actPair cyc1⁻¹.1 p) = a.1 p := by
    intro p
    obtain ⟨s, rfl⟩ := pairEquiv.surjective p
    rcases s with k | k
    · change u₀ (adjPair k) - u₀ (actPair cyc1⁻¹.1 (adjPair k)) = a.1 (adjPair k)
      rw [actPair_cyc1_inv_adj, hu₀_adj, hu₀_adj, partialSum5_diff hadj]
    · change u₀ (diagPair k) - u₀ (actPair cyc1⁻¹.1 (diagPair k)) = a.1 (diagPair k)
      rw [actPair_cyc1_inv_diag, hu₀_diag, hu₀_diag, partialSum5_diff hdiag]
  rcases zmod2_eq_zero_or_one (∑ p : Pair5, u₀ p) with hs0 | hs1
  · exact ⟨⟨u₀, hs0⟩, Subtype.ext (funext hu₀_diff)⟩
  · let ind : Pair5 → ZMod 2 := fun p =>
      match pairEquiv.symm p with
      | Sum.inl _ => 1
      | Sum.inr _ => 0
    have hind_adj : ∀ k, ind (adjPair k) = 1 := fun k => by
      have he : pairEquiv.symm (adjPair k) = Sum.inl k :=
        pairEquiv.symm_apply_apply (Sum.inl k)
      dsimp only [ind]; rw [he]
    have hind_diag : ∀ k, ind (diagPair k) = 0 := fun k => by
      have he : pairEquiv.symm (diagPair k) = Sum.inr k :=
        pairEquiv.symm_apply_apply (Sum.inr k)
      dsimp only [ind]; rw [he]
    have hind_sum : (∑ p : Pair5, ind p) = 1 := by
      rw [sum_pair5, Finset.sum_congr rfl (fun k _ => hind_adj k),
        Finset.sum_congr rfl (fun k _ => hind_diag k)]
      have h5 : (5 : ZMod 2) = 1 := rfl
      simp [h5]
    have hind_inv : ∀ p, ind (actPair cyc1⁻¹.1 p) = ind p := by
      intro p
      obtain ⟨s, rfl⟩ := pairEquiv.surjective p
      rcases s with k | k
      · change ind (actPair cyc1⁻¹.1 (adjPair k)) = ind (adjPair k)
        rw [actPair_cyc1_inv_adj, hind_adj, hind_adj]
      · change ind (actPair cyc1⁻¹.1 (diagPair k)) = ind (diagPair k)
        rw [actPair_cyc1_inv_diag, hind_diag, hind_diag]
    have hu₀i : (∑ p : Pair5, (u₀ + ind) p) = 0 := by
      change (∑ p : Pair5, (u₀ p + ind p)) = 0
      rw [Finset.sum_add_distrib, hs1, hind_sum, zmod2_add_self]
    refine ⟨⟨u₀ + ind, hu₀i⟩, ?_⟩
    apply Subtype.ext; funext p
    change (u₀ p + ind p) - (u₀ (actPair cyc1⁻¹.1 p) + ind (actPair cyc1⁻¹.1 p)) = a.1 p
    rw [hind_inv, ← hu₀_diff p]
    ring

lemma even_eq_cyc1_add_cyc2 (w : EvenVec) :
    ∃ u₁ u₂ : EvenVec, w = (u₁ - actEven cyc1 u₁) + (u₂ - actEven cyc2 u₂) := by
  rcases zmod2_eq_zero_or_one (∑ k : Fin 5, w.1 (adjPair k)) with h0 | h1
  · obtain ⟨u₁, hu₁⟩ := even_in_im_cyc1 h0
    refine ⟨u₁, 0, ?_⟩
    rw [hu₁, actEven_zero, sub_zero, add_zero]
  · let p₀ : Pair5 := mkPair 0 1 (by omega)
    let q₀ : Pair5 := mkPair 2 4 (by omega)
    let u₂ : EvenVec := twoPairEven p₀ q₀
    let b : EvenVec := u₂ - actEven cyc2 u₂
    have hc2 := mkFiveCycle_apply (a := 0) (b := 1) (c := 3) (d := 4) (e := 2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have inv_map : ∀ (g : A5) (p q : Pair5), actPair g⁻¹.1 p = q ↔ p = actPair g.1 q := by
      intro g p q
      constructor
      · rintro rfl; rw [← actPair_mul, show g.1 * g⁻¹.1 = 1 from mul_inv_cancel g.1, actPair_one]
      · rintro rfl; rw [← actPair_mul, show g⁻¹.1 * g.1 = 1 from inv_mul_cancel g.1, actPair_one]
    have hcp : actPair cyc2.1 p₀ = mkPair 1 3 (by omega) := by
      rw [actPair_mkPair]
      refine Subtype.ext ?_
      change ({cyc2.1 0, cyc2.1 1} : Finset (Fin 5)) = {1, 3}
      rw [show cyc2.1 0 = 1 from hc2.1, show cyc2.1 1 = 3 from hc2.2.1]
    have hcq : actPair cyc2.1 q₀ = mkPair 0 2 (by omega) := by
      rw [actPair_mkPair]
      refine Subtype.ext ?_
      change ({cyc2.1 2, cyc2.1 4} : Finset (Fin 5)) = {0, 2}
      rw [show cyc2.1 2 = 0 from hc2.2.2.2.2, show cyc2.1 4 = 2 from hc2.2.2.2.1]
    have hbadj : (∑ k : Fin 5, b.1 (adjPair k)) = 1 := by
      let r₀ : Pair5 := mkPair 1 3 (by omega)
      let s₀ : Pair5 := mkPair 0 2 (by omega)
      have eval_b : ∀ p : Pair5, b.1 p =
          ((if p = p₀ then 1 else 0) + (if p = q₀ then 1 else 0)) -
          ((if p = r₀ then 1 else 0) + (if p = s₀ then 1 else 0)) := fun p => by
        change u₂.1 p - u₂.1 (actPair cyc2⁻¹.1 p) = _
        simp only [u₂, twoPairEven, inv_map cyc2, hcp, hcq, r₀, s₀]
      have pne : ∀ {x y z t : Fin 5} (h1 : x ≠ y) (h2 : z ≠ t),
          ¬ ((x = z ∧ y = t) ∨ (x = t ∧ y = z)) → mkPair x y h1 ≠ mkPair z t h2 :=
        fun h1 h2 hn he => hn ((mkPair_eq_iff h1 h2).mp he)
      have v0 : b.1 (adjPair 0) = 1 := by
        rw [show adjPair 0 = p₀ from rfl, eval_b, if_pos rfl, if_neg (pne _ _ (by omega)),
          if_neg (pne _ _ (by omega)), if_neg (pne _ _ (by omega))]
        ring
      have v1 : b.1 (adjPair 1) = 0 := by
        rw [show adjPair 1 = mkPair 1 2 (by omega) from rfl, eval_b,
          if_neg (pne _ _ (by omega)), if_neg (pne _ _ (by omega)),
          if_neg (pne _ _ (by omega)), if_neg (pne _ _ (by omega))]
        ring
      have v2 : b.1 (adjPair 2) = 0 := by
        rw [show adjPair 2 = mkPair 2 3 (by omega) from rfl, eval_b,
          if_neg (pne _ _ (by omega)), if_neg (pne _ _ (by omega)),
          if_neg (pne _ _ (by omega)), if_neg (pne _ _ (by omega))]
        ring
      have v3 : b.1 (adjPair 3) = 0 := by
        rw [show adjPair 3 = mkPair 3 4 (by omega) from rfl, eval_b,
          if_neg (pne _ _ (by omega)), if_neg (pne _ _ (by omega)),
          if_neg (pne _ _ (by omega)), if_neg (pne _ _ (by omega))]
        ring
      have v4 : b.1 (adjPair 4) = 0 := by
        have h4 : adjPair 4 = mkPair 4 0 (by omega) := rfl
        rw [h4, eval_b, if_neg (pne _ _ (by omega)), if_neg (pne _ _ (by omega)),
          if_neg (pne _ _ (by omega)), if_neg (pne _ _ (by omega))]
        ring
      rw [Fin.sum_univ_five, v0, v1, v2, v3, v4]
      ring
    have hwb : (∑ k : Fin 5, (w - b).1 (adjPair k)) = 0 := by
      change (∑ k : Fin 5, (w.1 (adjPair k) - b.1 (adjPair k))) = 0
      rw [Finset.sum_sub_distrib, h1, hbadj, sub_self]
    obtain ⟨u₁, hu₁⟩ := even_in_im_cyc1 hwb
    refine ⟨u₁, u₂, ?_⟩
    rw [hu₁]; change w = w - b + b; abel

lemma pure_vec_eq_two_comm (v : Vec3) :
    ∃ x₁ y₁ x₂ y₂ : TargetGroup, (⟨v, 1⟩ : TargetGroup) = ⁅x₁, y₁⁆ * ⁅x₂, y₂⁆ := by
  choose u₁ u₂ hu using fun j : Fin 3 => even_eq_cyc1_add_cyc2 (v j)
  refine ⟨⟨u₁, 1⟩, ⟨0, cyc1⟩, ⟨u₂, 1⟩, ⟨0, cyc2⟩, ?_⟩
  rw [comm_vec_perm, comm_vec_perm, target_mul, actVec_one, mul_one]
  congr 1; funext j; exact hu j

lemma zElem_is_two_comm : ∃ x₁ y₁ x₂ y₂ : TargetGroup, zElem = ⁅x₁, y₁⁆ * ⁅x₂, y₂⁆ :=
  pure_vec_eq_two_comm zVec

lemma five_cases {a b c d e : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) (r : Fin 5) :
    r = a ∨ r = b ∨ r = c ∨ r = d ∨ r = e := by
  have huniv : ({a, b, c, d, e} : Finset (Fin 5)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde])
  simpa [or_assoc] using (show r ∈ ({a, b, c, d, e} : Finset (Fin 5)) from
    huniv.symm ▸ Finset.mem_univ r)

lemma a5_fiveCycle_is_comm {k : A5} {a b c d e : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hka : k.1 a = b) (hkb : k.1 b = c) (hkc : k.1 c = d)
    (hkd : k.1 d = e) (hke : k.1 e = a) :
    ∃ p q : A5, k = ⁅p, q⁆ := by
  let p : A5 := mkFiveCycle a d b e c had hab hae hac
  let q : A5 := mkDoubleSwap a e b d hae hbd
  have hp := mkFiveCycle_apply had hab hae hac hbd.symm hde hcd.symm hbe hbc hce.symm
  have hq := mkDoubleSwap_apply hae hab had hac hbe.symm hde.symm hce.symm hbd hbc hcd.symm
  refine ⟨p, q, a5_eq_comm_of_apply fun r => ?_⟩
  rcases five_cases hab hac had hae hbc hbd hbe hcd hce hde r with rfl | rfl | rfl | rfl | rfl
  · rw [hka, a5_inv_apply hq.2.1, a5_inv_apply hp.2.2.1, hq.2.2.1, hp.2.1]
  · rw [hkb, a5_inv_apply hq.2.2.2.1, a5_inv_apply hp.1, hq.1, hp.2.2.2.1]
  · rw [hkc, a5_inv_apply hq.2.2.2.2, a5_inv_apply hp.2.2.2.1, hq.2.1, hp.1]
  · rw [hkd, a5_inv_apply hq.2.2.1, a5_inv_apply hp.2.1, hq.2.2.2.1, hp.2.2.1]
  · rw [hke, a5_inv_apply hq.1, a5_inv_apply hp.2.2.2.2, hq.2.2.2.2, hp.2.2.2.2]

lemma a5_doubleSwap_is_comm {k : A5} {a b c d e : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hka : k.1 a = b) (hkb : k.1 b = a) (hkc : k.1 c = d)
    (hkd : k.1 d = c) (hke : k.1 e = e) :
    ∃ p q : A5, k = ⁅p, q⁆ := by
  let p : A5 := mkThreeCycle a b c hab hbc
  let q : A5 := mkThreeCycle a b d hab hbd
  have hp := mkThreeCycle_apply hab hac had hae hbc hbd hbe hcd hce
  have hq := mkThreeCycle_apply hab had hac hae hbd hbc hbe hcd.symm hde
  refine ⟨p, q, a5_eq_comm_of_apply fun r => ?_⟩
  rcases five_cases hab hac had hae hbc hbd hbe hcd hce hde r with rfl | rfl | rfl | rfl | rfl
  · rw [hka, a5_inv_apply hq.2.2.1, a5_inv_apply hp.2.2.2.1, hq.2.2.1, hp.1]
  · rw [hkb, a5_inv_apply hq.1, a5_inv_apply hp.2.2.1, hq.2.2.2.1, hp.2.2.1]
  · rw [hkc, a5_inv_apply hq.2.2.2.1, a5_inv_apply hp.2.1, hq.2.1, hp.2.2.2.1]
  · rw [hkd, a5_inv_apply hq.2.1, a5_inv_apply hp.1, hq.1, hp.2.1]
  · rw [hke, a5_inv_apply hq.2.2.2.2, a5_inv_apply hp.2.2.2.2, hq.2.2.2.2, hp.2.2.2.2]

lemma a5_threeCycle_is_comm {k : A5} {a b c d e : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hka : k.1 a = b) (hkb : k.1 b = c) (hkc : k.1 c = a)
    (hkd : k.1 d = d) (hke : k.1 e = e) :
    ∃ p q : A5, k = ⁅p, q⁆ := by
  let p : A5 := mkDoubleSwap a c d e hac hde
  let q : A5 := mkDoubleSwap b c d e hbc hde
  have hp := mkDoubleSwap_apply hac had hae hab hcd hce hbc.symm hde hbd.symm hbe.symm
  have hq := mkDoubleSwap_apply hbc hbd hbe hab.symm hcd hce hac.symm hde had.symm hae.symm
  refine ⟨p, q, a5_eq_comm_of_apply fun r => ?_⟩
  rcases five_cases hab hac had hae hbc hbd hbe hcd hce hde r with rfl | rfl | rfl | rfl | rfl
  · rw [hka, a5_inv_apply hq.2.2.2.2, a5_inv_apply hp.2.1, hq.2.1, hp.2.2.2.2]
  · rw [hkb, a5_inv_apply hq.2.1, a5_inv_apply hp.1, hq.2.2.2.2, hp.1]
  · rw [hkc, a5_inv_apply hq.1, a5_inv_apply hp.2.2.2.2, hq.1, hp.2.1]
  · rw [hkd, a5_inv_apply hq.2.2.2.1, a5_inv_apply hp.2.2.1, hq.2.2.1, hp.2.2.2.1]
  · rw [hke, a5_inv_apply hq.2.2.1, a5_inv_apply hp.2.2.2.1, hq.2.2.2.1, hp.2.2.1]

lemma not_two_plus_three_even {k : A5} {a b x y z : Fin 5}
    (hab : a ≠ b) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hbx : b ≠ x) (hby : b ≠ y) (hbz : b ≠ z)
    (hka : k.1 a = b) (hkb : k.1 b = a)
    (hkx : k.1 x = y) (hky : k.1 y = z) (hkz : k.1 z = x) : False := by
  have hkeq : k.1 = Equiv.swap a b * (mkThreeCycle x y z hxy hyz).1 := by
    have ht := mkThreeCycle_apply hxy hxz hax.symm hbx.symm hyz hay.symm hby.symm haz.symm hbz.symm
    refine Equiv.ext fun r => ?_
    change k.1 r = Equiv.swap a b ((mkThreeCycle x y z hxy hyz).1 r)
    rcases five_cases hab hax hay haz hbx hby hbz hxy hxz hyz r with rfl | rfl | rfl | rfl | rfl
    · rw [hka, ht.2.2.2.1, Equiv.swap_apply_left]
    · rw [hkb, ht.2.2.2.2, Equiv.swap_apply_right]
    · rw [hkx, ht.1, Equiv.swap_apply_of_ne_of_ne hay.symm hby.symm]
    · rw [hky, ht.2.1, Equiv.swap_apply_of_ne_of_ne haz.symm hbz.symm]
    · rw [hkz, ht.2.2.1, Equiv.swap_apply_of_ne_of_ne hax.symm hbx.symm]
  have hsign : Equiv.Perm.sign k.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp k.2
  have htsign : Equiv.Perm.sign (mkThreeCycle x y z hxy hyz).1 = 1 :=
    Equiv.Perm.mem_alternatingGroup.mp (mkThreeCycle x y z hxy hyz).2
  rw [hkeq, map_mul, Equiv.Perm.sign_swap hab, htsign] at hsign
  exact absurd hsign (by norm_num)

/-- Every element of `A_5` is a single commutator in `A_5`. -/
lemma a5_eq_comm (k : A5) : ∃ p q : A5, k = ⁅p, q⁆ := by
  let F : Finset (Fin 5) := Finset.univ.filter (fun x : Fin 5 => k.1 x = x)
  have hF_le : F.card ≤ 5 := (Finset.card_le_univ F).trans (by norm_num)
  have hmove_iff : ∀ x : Fin 5, x ∈ Fᶜ ↔ k.1 x ≠ x := fun x => by simp [F]
  have hcompl_card : Fᶜ.card = 5 - F.card := by
    have h1 := Finset.card_add_card_compl F
    rw [Fintype.card_fin] at h1; omega
  by_cases hge3 : 3 ≤ F.card
  · have hk1 : k = 1 := by
      by_contra hne
      have hmv : ∃ a : Fin 5, k.1 a ≠ a := by
        by_contra hall; push Not at hall; exact hne (Subtype.ext (Equiv.ext hall))
      obtain ⟨a, ha⟩ := hmv
      let b : Fin 5 := k.1 a
      have hab : a ≠ b := ha.symm
      have haFc : a ∈ Fᶜ := (hmove_iff a).mpr ha
      have hbFc : b ∈ Fᶜ := (hmove_iff b).mpr (fun h => ha (k.1.injective h))
      have hsub : ({a, b} : Finset (Fin 5)) ⊆ Fᶜ := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact haFc
        · rw [Finset.mem_singleton.mp hx]; exact hbFc
      have hFc_eq : Fᶜ = {a, b} :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; omega)).symm
      have hkb : k.1 b = a := by
        have h1 : k.1 b ∈ Fᶜ :=
          (hmove_iff _).mpr (fun h => (hmove_iff b).mp hbFc (k.1.injective h))
        rw [hFc_eq] at h1
        rcases Finset.mem_insert.mp h1 with h | h
        · exact h
        · exact absurd (Finset.mem_singleton.mp h) ((hmove_iff b).mp hbFc)
      have hswap : k.1 = Equiv.swap a b := by
        ext x
        by_cases hxa : x = a
        · subst hxa; simp [b]
        · by_cases hxb : x = b
          · subst hxb; rw [hkb, Equiv.swap_apply_right]
          · have hxF : x ∉ Fᶜ := by rw [hFc_eq]; simp [hxa, hxb]
            rw [Classical.not_not.mp ((hmove_iff x).not.mp hxF),
              Equiv.swap_apply_of_ne_of_ne hxa hxb]
      have hsign : Equiv.Perm.sign k.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp k.2
      rw [hswap, Equiv.Perm.sign_swap hab] at hsign
      exact absurd hsign (by norm_num)
    exact ⟨1, 1, by simp [hk1]⟩
  · interval_cases hFc : F.card
    · have hmv : ∀ x : Fin 5, k.1 x ≠ x := fun x =>
        (hmove_iff x).mp (Finset.mem_compl.mpr fun h =>
          Finset.notMem_empty x (Finset.card_eq_zero.mp hFc ▸ h))
      let a : Fin 5 := 0
      let b : Fin 5 := k.1 a
      let c : Fin 5 := k.1 b
      have hab : a ≠ b := (hmv a).symm
      have hbc : b ≠ c := (hmv b).symm
      have hac : a ≠ c := by
        intro hca
        have hrem : ({a, b}ᶜ : Finset (Fin 5)).card = 3 := by
          have h1 := Finset.card_add_card_compl ({a, b} : Finset (Fin 5))
          rw [Finset.card_pair hab, Fintype.card_fin] at h1; omega
        obtain ⟨u, v, w, huv, huw, hvw, hset⟩ := Finset.card_eq_three.mp hrem
        have hmap : ∀ r ∈ ({a, b}ᶜ : Finset (Fin 5)), k.1 r ∈ ({a, b}ᶜ : Finset (Fin 5)) := by
          intro r hr; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at hr ⊢
          rintro (h | h)
          · exact hr (Or.inr (k.1.injective (h.trans hca)))
          · exact hr (Or.inl (k.1.injective h))
        have h3 : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
            ({a, b}ᶜ : Finset (Fin 5)) = {x, y, z} → k.1 x = y → False := by
          intro x y z hxy hxz hyz hxyz hkx
          have hmem : ∀ r ∈ ({x, y, z} : Finset (Fin 5)), k.1 r = x ∨ k.1 r = y ∨ k.1 r = z :=
            fun r hr => by
              have h1 := hmap r (by rwa [hxyz])
              rw [hxyz] at h1; simpa [or_assoc] using h1
          have hky : k.1 y = z := by
            rcases hmem y (by simp) with h | h | h
            · rcases hmem z (by simp) with h1 | h1 | h1
              · exact absurd (k.1.injective (h1.trans h.symm)) hyz.symm
              · exact absurd (k.1.injective (h1.trans hkx.symm)) hxz.symm
              · exact absurd h1 (hmv z)
            · exact absurd h (hmv y)
            · exact h
          have hkz : k.1 z = x := by
            rcases hmem z (by simp) with h | h | h
            · exact h
            · exact absurd (k.1.injective (h.trans hkx.symm)) hxz.symm
            · exact absurd (k.1.injective (h.trans hky.symm)) hyz.symm
          have hna : a ≠ x ∧ a ≠ y ∧ a ≠ z := by
            simpa [not_or] using (show a ∉ ({x, y, z} : Finset (Fin 5)) by rw [← hxyz]; simp)
          have hnb : b ≠ x ∧ b ≠ y ∧ b ≠ z := by
            simpa [not_or] using (show b ∉ ({x, y, z} : Finset (Fin 5)) by rw [← hxyz]; simp)
          exact not_two_plus_three_even hab hxy hxz hyz hna.1 hna.2.1 hna.2.2
            hnb.1 hnb.2.1 hnb.2.2 rfl hca.symm hkx hky hkz
        have hu1 := hmap u (by rw [hset]; simp)
        rw [hset] at hu1
        rcases (show k.1 u = u ∨ k.1 u = v ∨ k.1 u = w by simpa [or_assoc] using hu1) with
          h | h | h
        · exact hmv u h
        · exact h3 u v w huv huw hvw hset h
        · exact h3 u w v huw huv hvw.symm (by rw [hset]; ext; simp; tauto) h
      let d : Fin 5 := k.1 c
      have hcd : c ≠ d := (hmv c).symm
      have hbd : b ≠ d := fun h => hac (k.1.injective h)
      have had : a ≠ d := by
        intro hda
        have hrem : ({a, b, c}ᶜ : Finset (Fin 5)).card = 2 := by
          have h1 := Finset.card_add_card_compl ({a, b, c} : Finset (Fin 5))
          have hc3 : ({a, b, c} : Finset (Fin 5)).card = 3 := by simp [hab, hac, hbc]
          rw [hc3, Fintype.card_fin] at h1; omega
        obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp hrem
        have hmap : ∀ r ∈ ({a, b, c}ᶜ : Finset (Fin 5)),
            k.1 r ∈ ({a, b, c}ᶜ : Finset (Fin 5)) := by
          intro r hr; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at hr ⊢
          rintro (h | h | h)
          · exact hr (Or.inr (Or.inr (k.1.injective (h.trans hda))))
          · exact hr (Or.inl (k.1.injective h))
          · exact hr (Or.inr (Or.inl (k.1.injective h)))
        have hku : k.1 u = v := by
          have h1 := hmap u (by rw [hset]; simp); rw [hset] at h1
          exact (show k.1 u = u ∨ k.1 u = v by simpa using h1).resolve_left (hmv u)
        have hkv : k.1 v = u := by
          have h1 := hmap v (by rw [hset]; simp); rw [hset] at h1
          exact (show k.1 v = u ∨ k.1 v = v by simpa using h1).resolve_right (hmv v)
        have hnu : u ≠ a ∧ u ≠ b ∧ u ≠ c := by
          simpa [not_or] using
            Finset.mem_compl.mp (show u ∈ ({a, b, c}ᶜ : Finset _) by rw [hset]; simp)
        have hnv : v ≠ a ∧ v ≠ b ∧ v ≠ c := by
          simpa [not_or] using
            Finset.mem_compl.mp (show v ∈ ({a, b, c}ᶜ : Finset _) by rw [hset]; simp)
        exact not_two_plus_three_even huv hab hac hbc hnu.1 hnu.2.1 hnu.2.2
          hnv.1 hnv.2.1 hnv.2.2 hku hkv rfl rfl hda.symm
      let e : Fin 5 := k.1 d
      have hde : d ≠ e := (hmv d).symm
      have hce : c ≠ e := fun h => hbd (k.1.injective h)
      have hbe : b ≠ e := fun h => had (k.1.injective h)
      have hae : a ≠ e := by
        intro hea
        have hrem : ({a, b, c, d}ᶜ : Finset (Fin 5)).card = 1 := by
          have h1 := Finset.card_add_card_compl ({a, b, c, d} : Finset (Fin 5))
          have hc4 : ({a, b, c, d} : Finset (Fin 5)).card = 4 := by
            simp [hab, hac, had, hbc, hbd, hcd]
          rw [hc4, Fintype.card_fin] at h1; omega
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hrem
        have hu_not : u ∉ ({a, b, c, d} : Finset (Fin 5)) :=
          Finset.mem_compl.mp (by rw [hu]; simp)
        have hku_not : k.1 u ∉ ({a, b, c, d} : Finset (Fin 5)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_not ⊢
          rintro (h | h | h | h)
          · exact hu_not (Or.inr (Or.inr (Or.inr (k.1.injective (h.trans hea)))))
          · exact hu_not (Or.inl (k.1.injective h))
          · exact hu_not (Or.inr (Or.inl (k.1.injective h)))
          · exact hu_not (Or.inr (Or.inr (Or.inl (k.1.injective h))))
        have hku_c : k.1 u ∈ ({a, b, c, d}ᶜ : Finset (Fin 5)) := Finset.mem_compl.mpr hku_not
        rw [hu] at hku_c
        exact hmv u (Finset.mem_singleton.mp hku_c)
      have hke : k.1 e = a := by
        have huniv : ({a, b, c, d, e} : Finset (Fin 5)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde])
        have h1 : k.1 e ∈ ({a, b, c, d, e} : Finset (Fin 5)) := huniv.symm ▸ Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h | h | h | h | h
        · exact h
        · exact absurd (k.1.injective h) hae.symm
        · exact absurd (k.1.injective h) hbe.symm
        · exact absurd (k.1.injective h) hce.symm
        · exact absurd h (hmv e)
      exact a5_fiveCycle_is_comm hab hac had hae hbc hbd hbe hcd hce hde rfl rfl rfl rfl hke
    · obtain ⟨e, he⟩ := Finset.card_eq_one.mp hFc
      have hke : k.1 e = e := (Finset.mem_filter.mp (show e ∈ F by rw [he]; simp)).2
      have hFc4 : Fᶜ.card = 4 := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < Fᶜ.card)
      have hka_ne : k.1 a ≠ a := (hmove_iff a).mp ha
      let b : Fin 5 := k.1 a
      have hab : a ≠ b := hka_ne.symm
      have hb : b ∈ Fᶜ := (hmove_iff b).mpr (fun h => hka_ne (k.1.injective h))
      have hsub : ({a, b} : Finset (Fin 5)) ⊆ Fᶜ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact ha; exact hb
      obtain ⟨c, d, hcd, hcd_eq⟩ := Finset.card_eq_two.mp
        (show (Fᶜ \ {a, b}).card = 2 by
          rw [Finset.card_sdiff_of_subset hsub, hFc4, Finset.card_pair hab])
      have hc_m : c ∈ Fᶜ \ {a, b} := by rw [hcd_eq]; simp
      have hd_m : d ∈ Fᶜ \ {a, b} := by rw [hcd_eq]; simp
      have hac : a ≠ c := fun h => (Finset.mem_sdiff.mp hc_m).2 (by simp [h])
      have hbc : b ≠ c := fun h => (Finset.mem_sdiff.mp hc_m).2 (by simp [h])
      have had : a ≠ d := fun h => (Finset.mem_sdiff.mp hd_m).2 (by simp [h])
      have hbd : b ≠ d := fun h => (Finset.mem_sdiff.mp hd_m).2 (by simp [h])
      have hne_e : ∀ x ∈ Fᶜ, x ≠ e := fun x hx h =>
        (Finset.mem_compl.mp hx) (by rw [he]; simp [h])
      have hae := hne_e a ha; have hbe := hne_e b hb
      have hce := hne_e c (Finset.mem_sdiff.mp hc_m).1
      have hde := hne_e d (Finset.mem_sdiff.mp hd_m).1
      have hmap4 : ∀ x ∈ Fᶜ, k.1 x = a ∨ k.1 x = b ∨ k.1 x = c ∨ k.1 x = d := by
        intro x hx
        have hkx : k.1 x ∈ Fᶜ := (hmove_iff _).mpr (fun h => (hmove_iff x).mp hx (k.1.injective h))
        by_cases h1 : k.1 x ∈ ({a, b} : Finset (Fin 5))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1; tauto
        · have h2 : k.1 x ∈ ({c, d} : Finset (Fin 5)) := hcd_eq ▸ Finset.mem_sdiff.mpr ⟨hkx, h1⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2; tauto
      have no4 : ∀ u v, u ≠ v → a ≠ u → a ≠ v → b ≠ u → b ≠ v → u ≠ e → v ≠ e →
          u ∈ Fᶜ → v ∈ Fᶜ → k.1 b = u → False := by
        intro u v huv hau hav hbu hbv hue hve huF hvF hkbu
        have huniv : ({a, b, u, v, e} : Finset (Fin 5)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simp [hab, hau, hav, hae, hbu, hbv, hbe, huv, hue, hve])
        have hcases : ∀ x, x = a ∨ x = b ∨ x = u ∨ x = v ∨ x = e := fun x => by
          simpa [or_assoc] using (show x ∈ ({a, b, u, v, e} : Finset (Fin 5)) from
            huniv.symm ▸ Finset.mem_univ x)
        have hku : k.1 u = v := by
          rcases hcases (k.1 u) with h | h | h | h | h
          · rcases hcases (k.1 v) with h1 | h1 | h1 | h1 | h1
            · exact absurd (k.1.injective (h1.trans h.symm)) huv.symm
            · exact absurd (k.1.injective h1) hav.symm
            · exact absurd (k.1.injective (h1.trans hkbu.symm)) hbv.symm
            · exact absurd h1 ((hmove_iff v).mp hvF)
            · exact absurd (k.1.injective (h1.trans hke.symm)) hve
          · exact absurd (k.1.injective h) hau.symm
          · exact absurd h ((hmove_iff u).mp huF)
          · exact h
          · exact absurd (k.1.injective (h.trans hke.symm)) hue
        have hkv : k.1 v = a := by
          rcases hcases (k.1 v) with h | h | h | h | h
          · exact h
          · exact absurd (k.1.injective h) hav.symm
          · exact absurd (k.1.injective (h.trans hkbu.symm)) hbv.symm
          · exact absurd (k.1.injective (h.trans hku.symm)) huv.symm
          · exact absurd (k.1.injective (h.trans hke.symm)) hve
        have hkeq : k.1 = Equiv.swap a v * (mkThreeCycle a b u hab hbu).1 := by
          have ht := mkThreeCycle_apply hab hau hav hae hbu hbv hbe huv hue
          refine Equiv.ext fun r => ?_
          change k.1 r = Equiv.swap a v ((mkThreeCycle a b u hab hbu).1 r)
          rcases hcases r with rfl | rfl | rfl | rfl | rfl
          · rw [ht.1, Equiv.swap_apply_of_ne_of_ne hab.symm hbv]
          · rw [hkbu, ht.2.1, Equiv.swap_apply_of_ne_of_ne hau.symm huv]
          · rw [hku, ht.2.2.1, Equiv.swap_apply_left]
          · rw [hkv, ht.2.2.2.1, Equiv.swap_apply_right]
          · rw [hke, ht.2.2.2.2, Equiv.swap_apply_of_ne_of_ne hae.symm hve.symm]
        have hsign : Equiv.Perm.sign k.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp k.2
        have htsign : Equiv.Perm.sign (mkThreeCycle a b u hab hbu).1 = 1 :=
          Equiv.Perm.mem_alternatingGroup.mp (mkThreeCycle a b u hab hbu).2
        rw [hkeq, map_mul, Equiv.Perm.sign_swap hav, htsign] at hsign
        exact absurd hsign (by norm_num)
      have hkb : k.1 b = a := by
        rcases hmap4 b hb with h | h | h | h
        · exact h
        · exact absurd h ((hmove_iff b).mp hb)
        · exact absurd h (no4 c d hcd hac had hbc hbd hce hde
            (Finset.mem_sdiff.mp hc_m).1 (Finset.mem_sdiff.mp hd_m).1)
        · exact absurd h (no4 d c hcd.symm had hac hbd hbc hde hce
            (Finset.mem_sdiff.mp hd_m).1 (Finset.mem_sdiff.mp hc_m).1)
      have hkc : k.1 c = d := by
        rcases hmap4 c (Finset.mem_sdiff.mp hc_m).1 with h | h | h | h
        · exact absurd (k.1.injective (h.trans hkb.symm)) hbc.symm
        · exact absurd (k.1.injective h) hac.symm
        · exact absurd h ((hmove_iff c).mp (Finset.mem_sdiff.mp hc_m).1)
        · exact h
      have hkd : k.1 d = c := by
        rcases hmap4 d (Finset.mem_sdiff.mp hd_m).1 with h | h | h | h
        · exact absurd (k.1.injective (h.trans hkb.symm)) hbd.symm
        · exact absurd (k.1.injective h) had.symm
        · exact h
        · exact absurd h ((hmove_iff d).mp (Finset.mem_sdiff.mp hd_m).1)
      exact a5_doubleSwap_is_comm hab hac had hae hbc hbd hbe hcd hce hde rfl hkb hkc hkd hke
    · obtain ⟨d, e, hde, hde_eq⟩ := Finset.card_eq_two.mp hFc
      have hkd : k.1 d = d := (Finset.mem_filter.mp (show d ∈ F by rw [hde_eq]; simp)).2
      have hke : k.1 e = e := (Finset.mem_filter.mp (show e ∈ F by rw [hde_eq]; simp)).2
      have hFc3 : Fᶜ.card = 3 := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < Fᶜ.card)
      have hka_ne : k.1 a ≠ a := (hmove_iff a).mp ha
      let b : Fin 5 := k.1 a
      have hab : a ≠ b := hka_ne.symm
      have hb : b ∈ Fᶜ := (hmove_iff b).mpr (fun h => hka_ne (k.1.injective h))
      have hsub : ({a, b} : Finset (Fin 5)) ⊆ Fᶜ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact ha; exact hb
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp
        (show (Fᶜ \ {a, b}).card = 1 by
          rw [Finset.card_sdiff_of_subset hsub, hFc3, Finset.card_pair hab])
      have hc_m : c ∈ Fᶜ \ {a, b} := by rw [hc_eq]; simp
      have hac : a ≠ c := fun h => (Finset.mem_sdiff.mp hc_m).2 (by simp [h])
      have hbc : b ≠ c := fun h => (Finset.mem_sdiff.mp hc_m).2 (by simp [h])
      have hne_de : ∀ x ∈ Fᶜ, x ≠ d ∧ x ≠ e := fun x hx =>
        ⟨fun h => (Finset.mem_compl.mp hx) (by rw [hde_eq]; simp [h]),
         fun h => (Finset.mem_compl.mp hx) (by rw [hde_eq]; simp [h])⟩
      obtain ⟨had, hae⟩ := hne_de a ha
      obtain ⟨hbd, hbe⟩ := hne_de b hb
      obtain ⟨hcd, hce⟩ := hne_de c (Finset.mem_sdiff.mp hc_m).1
      have hmap3 : ∀ x ∈ Fᶜ, k.1 x = a ∨ k.1 x = b ∨ k.1 x = c := by
        intro x hx
        have hkx : k.1 x ∈ Fᶜ := (hmove_iff _).mpr (fun h => (hmove_iff x).mp hx (k.1.injective h))
        by_cases h1 : k.1 x ∈ ({a, b} : Finset (Fin 5))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1; tauto
        · have h2 : k.1 x = c := Finset.mem_singleton.mp (hc_eq ▸ Finset.mem_sdiff.mpr ⟨hkx, h1⟩)
          exact Or.inr (Or.inr h2)
      have hkb : k.1 b = c := by
        rcases hmap3 b hb with h | h | h
        · rcases hmap3 c (Finset.mem_sdiff.mp hc_m).1 with h' | h' | h'
          · exact absurd (k.1.injective (h'.trans h.symm)) hbc.symm
          · exact absurd (k.1.injective h') hac.symm
          · exact absurd h' ((hmove_iff c).mp (Finset.mem_sdiff.mp hc_m).1)
        · exact absurd h ((hmove_iff b).mp hb)
        · exact h
      have hkc : k.1 c = a := by
        rcases hmap3 c (Finset.mem_sdiff.mp hc_m).1 with h | h | h
        · exact h
        · exact absurd (k.1.injective h) hac.symm
        · exact absurd (k.1.injective (h.trans hkb.symm)) hbc.symm
      exact a5_threeCycle_is_comm hab hac had hae hbc hbd hbe hcd hce hde rfl hkb hkc hkd hke

/-- Every element of `TargetGroup` is a product of `3` commutators. -/
lemma target_eq_three_comm (x : TargetGroup) :
    ∃ f : Fin 6 → TargetGroup, x = ⁅f 0, f 1⁆ * ⁅f 2, f 3⁆ * ⁅f 4, f 5⁆ := by
  obtain ⟨x₁, y₁, x₂, y₂, hv⟩ := pure_vec_eq_two_comm x.vec
  obtain ⟨p, q, hp⟩ := a5_eq_comm x.perm
  refine ⟨![x₁, y₁, x₂, y₂, ⟨0, p⟩, ⟨0, q⟩], ?_⟩
  change x = ⁅x₁, y₁⁆ * ⁅x₂, y₂⁆ * ⁅(⟨0, p⟩ : TargetGroup), (⟨0, q⟩ : TargetGroup)⁆
  rw [← hv, comm_pure_perm, ← hp, target_mul, actVec_one, add_zero, one_mul]

/-! ### Section 5: Extending stage homomorphisms to `GropeGroup` and proving `main` -/

def decEqStageHandle : ∀ n : ℕ, DecidableEq (StageHandle n)
  | 0 => inferInstanceAs (DecidableEq (Fin 6))
  | n + 1 =>
    let _ : DecidableEq (StageHandle n) := decEqStageHandle n
    inferInstanceAs (DecidableEq (StageHandle n × Fin 6))

noncomputable def threeCommWitness (x : TargetGroup) : Fin 6 → TargetGroup :=
  Classical.choose (target_eq_three_comm x)

lemma threeCommWitness_spec (x : TargetGroup) :
    ⁅threeCommWitness x 0, threeCommWitness x 1⁆ *
      ⁅threeCommWitness x 2, threeCommWitness x 3⁆ *
      ⁅threeCommWitness x 4, threeCommWitness x 5⁆ = x :=
  (Classical.choose_spec (target_eq_three_comm x)).symm

noncomputable def upwardAssign (n : ℕ) (α : StageHandle n → TargetGroup) :
    ∀ k : ℕ, StageHandle (n + k) → TargetGroup
  | 0 => α
  | k + 1 => fun p => threeCommWitness (upwardAssign n α k p.1) p.2

noncomputable def downwardAssign :
    ∀ m : ℕ, (StageHandle m → TargetGroup) → ∀ j : ℕ, j ≤ m → StageHandle j → TargetGroup
  | 0, β, j, hj =>
    have h0 : j = 0 := Nat.eq_zero_of_le_zero hj
    h0 ▸ β
  | m + 1, β, j, hj =>
    if hjm : j = m + 1 then hjm ▸ β
    else
      let β' : StageHandle m → TargetGroup := fun w =>
        ⁅β (w, 0), β (w, 1)⁆ * ⁅β (w, 2), β (w, 3)⁆ * ⁅β (w, 4), β (w, 5)⁆
      downwardAssign m β' j (Nat.lt_succ_iff.mp (lt_of_le_of_ne hj hjm))

lemma downwardAssign_self :
    ∀ (m : ℕ) (β : StageHandle m → TargetGroup) (h : m ≤ m),
      downwardAssign m β m h = β
  | 0, _, _ => rfl
  | _ + 1, _, _ => dif_pos rfl

lemma downwardAssign_step :
    ∀ (m : ℕ) (β : StageHandle m → TargetGroup) (j : ℕ) (hj : j + 1 ≤ m)
      (w : StageHandle j),
      downwardAssign m β j (Nat.le_of_succ_le hj) w =
        ⁅downwardAssign m β (j + 1) hj (w, 0), downwardAssign m β (j + 1) hj (w, 1)⁆ *
          ⁅downwardAssign m β (j + 1) hj (w, 2), downwardAssign m β (j + 1) hj (w, 3)⁆ *
          ⁅downwardAssign m β (j + 1) hj (w, 4), downwardAssign m β (j + 1) hj (w, 5)⁆
  | 0, _, _, hj, _ => absurd hj (Nat.not_succ_le_zero _)
  | m + 1, β, j, hj, w => by
    have hne0 : j ≠ m + 1 := by omega
    by_cases hjm : j + 1 = m + 1
    · have h1 : j = m := by omega
      subst h1
      rw [downwardAssign, dif_neg hne0, downwardAssign_self]
      simp only [downwardAssign, ↓reduceDIte]
    · conv_lhs => rw [downwardAssign, dif_neg hne0]
      have hrhs : ∀ i : Fin 6,
          downwardAssign (m + 1) β (j + 1) hj (w, i) =
            downwardAssign m (fun u =>
              ⁅β (u, 0), β (u, 1)⁆ * ⁅β (u, 2), β (u, 3)⁆ * ⁅β (u, 4), β (u, 5)⁆)
              (j + 1) (by omega) (w, i) := fun i => by
        rw [downwardAssign, dif_neg hjm]
      simp only [hrhs]
      exact downwardAssign_step m _ j (by omega) w

noncomputable def fullAssign (n : ℕ) (α : StageHandle n → TargetGroup) :
    (Σ m : ℕ, StageHandle m) → TargetGroup
  | ⟨m, w⟩ =>
    if h : m ≤ n then downwardAssign n α m h w
    else
      have heq : n + (m - n) = m := Nat.add_sub_of_le (Nat.le_of_not_ge h)
      upwardAssign n α (m - n) (heq.symm ▸ w)

lemma fullAssign_at (n : ℕ) (α : StageHandle n → TargetGroup) (w : StageHandle n) :
    fullAssign n α ⟨n, w⟩ = α w := by
  simp [fullAssign, downwardAssign_self]

lemma fullAssign_rel (n : ℕ) (α : StageHandle n → TargetGroup)
    (m : ℕ) (w : StageHandle m) :
    fullAssign n α ⟨m, w⟩ =
      ⁅fullAssign n α ⟨m + 1, (w, 0)⟩, fullAssign n α ⟨m + 1, (w, 1)⟩⁆ *
        ⁅fullAssign n α ⟨m + 1, (w, 2)⟩, fullAssign n α ⟨m + 1, (w, 3)⟩⁆ *
        ⁅fullAssign n α ⟨m + 1, (w, 4)⟩, fullAssign n α ⟨m + 1, (w, 5)⟩⁆ := by
  by_cases h1 : m + 1 ≤ n
  · have h0 : m ≤ n := Nat.le_of_succ_le h1
    simp only [fullAssign, dif_pos h0, h1, ↓reduceDIte]
    exact downwardAssign_step n α m h1 w
  · by_cases h0 : m = n
    · subst h0
      have hn1 : ¬ m + 1 ≤ m := by omega
      have hsub : m + 1 - m = 1 := by omega
      have hchild : ∀ i : Fin 6,
          fullAssign m α ⟨m + 1, (w, i)⟩ = threeCommWitness (α w) i := fun i => by
        simp only [fullAssign, dif_neg hn1]
        have cast_eq : ∀ (k : ℕ) (hk : m + k = m + 1) (hk1 : k = 1),
            upwardAssign m α k (hk.symm ▸ (w, i)) = threeCommWitness (α w) i := by
          rintro _ hk rfl; rfl
        exact cast_eq (m + 1 - m) (Nat.add_sub_of_le (by omega)) hsub
      simp only [fullAssign_at, hchild, threeCommWitness_spec]
    · have hgt : n < m := by omega
      have hnm : ¬ m ≤ n := by omega
      have hnm1 : ¬ m + 1 ≤ n := by omega
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = n + k := ⟨m - n, (Nat.add_sub_of_le hgt.le).symm⟩
      have hparent : fullAssign n α ⟨n + k, w⟩ = upwardAssign n α k w := by
        simp only [fullAssign, dif_neg hnm]
        have cast_p : ∀ (d : ℕ) (hd : n + d = n + k) (hdk : d = k),
            upwardAssign n α d (hd.symm ▸ w) = upwardAssign n α k w := by
          rintro _ hd rfl; rfl
        exact cast_p _ (Nat.add_sub_of_le (by omega)) (by omega)
      have hchild : ∀ i : Fin 6, fullAssign n α ⟨n + k + 1, (w, i)⟩ =
          threeCommWitness (upwardAssign n α k w) i := fun i => by
        simp only [fullAssign, dif_neg hnm1]
        have cast_c : ∀ (d : ℕ) (hd : n + d = n + k + 1) (hdk : d = k + 1),
            upwardAssign n α d (hd.symm ▸ (w, i)) =
              threeCommWitness (upwardAssign n α k w) i := by
          rintro _ hd rfl; rfl
        exact cast_c _ (Nat.add_sub_of_le (by omega)) (by omega)
      simp only [hparent, hchild, threeCommWitness_spec]

/-- Any assignment `StageHandle n → TargetGroup` extends to a homomorphism on all of `π_1(A)`. -/
noncomputable def extendStageHom (n : ℕ) (α : StageHandle n → TargetGroup) :
    GropeGroup →* TargetGroup :=
  PresentedGroup.toGroup (f := fullAssign n α) (by
    rintro _ ⟨m, w, rfl⟩
    simp only [genusThreeBoundary, map_mul, map_inv, map_commutatorElement, FreeGroup.lift_apply_of]
    rw [← fullAssign_rel n α m w, inv_mul_cancel])

lemma extendStageHom_of (n : ℕ) (α : StageHandle n → TargetGroup) (w : StageHandle n) :
    extendStageHom n α (PresentedGroup.of ⟨n, w⟩) = α w := by
  simp [extendStageHom, fullAssign_at]

lemma hasCommLenTwo_of_maps_to_z {s : GropeGroup} (h2 : IsCommutatorProduct 2 s)
    (Φ : GropeGroup →* TargetGroup) (hΦ : Φ s = zElem) :
    HasCommutatorLength s 2 := by
  refine ⟨h2, fun m hm hc => ?_⟩
  interval_cases m
  · change s = 1 at hc
    rw [hc, map_one] at hΦ
    exact zElem_ne_one hΦ.symm
  · rcases hc with ⟨h0, x, y, rfl, rfl⟩
    rw [one_mul, map_commutatorElement] at hΦ
    exact zElem_not_comm (Φ x) (Φ y) hΦ.symm

lemma isCommProd_two (p₁ q₁ p₂ q₂ : GropeGroup) :
    IsCommutatorProduct 2 (⁅p₁, q₁⁆ * ⁅p₂, q₂⁆) :=
  ⟨⁅p₁, q₁⁆, p₂, q₂, ⟨1, p₁, q₁, rfl, (one_mul _).symm⟩, rfl⟩

lemma fourAssign_spec (n : ℕ) (u₁ u₂ u₃ u₄ : StageHandle n)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄)
    (h23 : u₂ ≠ u₃) (h24 : u₂ ≠ u₄) (h34 : u₃ ≠ u₄)
    (t₁ t₂ t₃ t₄ : TargetGroup) :
    ∃ α : StageHandle n → TargetGroup,
      α u₁ = t₁ ∧ α u₂ = t₂ ∧ α u₃ = t₃ ∧ α u₄ = t₄ ∧
        ∀ v : StageHandle n, v ≠ u₁ → v ≠ u₂ → v ≠ u₃ → v ≠ u₄ → α v = 1 := by
  let _ : DecidableEq (StageHandle n) := decEqStageHandle n
  refine ⟨fun v => if v = u₁ then t₁ else if v = u₂ then t₂
    else if v = u₃ then t₃ else if v = u₄ then t₄ else 1, ?_⟩
  refine ⟨by simp, by simp [h12.symm], by simp [h13.symm, h23.symm],
    by simp [h14.symm, h24.symm, h34.symm], fun v h1 h2 h3 h4 => by simp [h1, h2, h3, h4]⟩

lemma comm_factor_identity {G : Type*} [Group G] (a k b d e : G) :
    (⁅a, b⁆ * ⁅d, e⁆) * (⁅e, d⁆ * ⁅b * a * b⁻¹, k * b⁻¹⁆) = ⁅a, k⁆ := by
  simp only [commutatorElement_def]
  group

lemma grope_of_eq_boundary (n : ℕ) (w : StageHandle n) :
    (PresentedGroup.of ⟨n, w⟩ : GropeGroup) =
      ⁅(PresentedGroup.of ⟨n + 1, (w, 0)⟩ : GropeGroup),
        (PresentedGroup.of ⟨n + 1, (w, 1)⟩ : GropeGroup)⁆ *
        ⁅(PresentedGroup.of ⟨n + 1, (w, 2)⟩ : GropeGroup),
          (PresentedGroup.of ⟨n + 1, (w, 3)⟩ : GropeGroup)⁆ *
        ⁅(PresentedGroup.of ⟨n + 1, (w, 4)⟩ : GropeGroup),
          (PresentedGroup.of ⟨n + 1, (w, 5)⟩ : GropeGroup)⁆ := by
  let r : FreeGroup (Σ m : ℕ, StageHandle m) :=
    (FreeGroup.of ⟨n, w⟩)⁻¹ * genusThreeBoundary fun i => ⟨n + 1, (w, i)⟩
  have hr : r ∈ gropeRelations := ⟨n, w, rfl⟩
  have hmk : PresentedGroup.mk gropeRelations r = 1 :=
    (QuotientGroup.eq_one_iff r).mpr (Subgroup.subset_normalClosure hr)
  have hmul : (PresentedGroup.of ⟨n, w⟩ : GropeGroup)⁻¹ *
      (⁅(PresentedGroup.of ⟨n + 1, (w, 0)⟩ : GropeGroup),
          (PresentedGroup.of ⟨n + 1, (w, 1)⟩ : GropeGroup)⁆ *
        ⁅(PresentedGroup.of ⟨n + 1, (w, 2)⟩ : GropeGroup),
          (PresentedGroup.of ⟨n + 1, (w, 3)⟩ : GropeGroup)⁆ *
        ⁅(PresentedGroup.of ⟨n + 1, (w, 4)⟩ : GropeGroup),
          (PresentedGroup.of ⟨n + 1, (w, 5)⟩ : GropeGroup)⁆) = 1 := by
    simpa only [r, genusThreeBoundary, PresentedGroup.of, map_mul, map_inv,
      map_commutatorElement] using hmk
  exact inv_mul_eq_one.mp hmul

theorem exists_generating_set_commLen_two :
    ∃ S : Set GropeGroup,
      Subgroup.closure S = ⊤ ∧ ∀ s ∈ S, HasCommutatorLength s 2 := by
  let S : Set GropeGroup := {s | HasCommutatorLength s 2}
  refine ⟨S, eq_top_iff.mpr ?_, fun _ hs => hs⟩
  obtain ⟨t₁, t₂, t₃, t₄, htz⟩ := zElem_is_two_comm
  suffices hgen : ∀ x : Σ n : ℕ, StageHandle n,
      (PresentedGroup.of x : GropeGroup) ∈ Subgroup.closure S by
    intro g _
    obtain ⟨word, rfl⟩ := QuotientGroup.mk_surjective g
    induction word using FreeGroup.induction_on with
    | C1 => exact (Subgroup.closure S).one_mem
    | of x => exact hgen x
    | inv_of x _ => exact (Subgroup.closure S).inv_mem (hgen x)
    | mul u v hu hv =>
      change (QuotientGroup.mk u : GropeGroup) * QuotientGroup.mk v ∈ Subgroup.closure S
      exact (Subgroup.closure S).mul_mem (hu trivial) (hv trivial)
  rintro ⟨n, w⟩
  let x : Fin 6 → GropeGroup := fun i => PresentedGroup.of ⟨n + 1, (w, i)⟩
  have hx : ∀ (α : StageHandle (n + 1) → TargetGroup) (i : Fin 6),
      extendStageHom (n + 1) α (x i) = α (w, i) :=
    fun α i => extendStageHom_of (n + 1) α (w, i)
  have child_ne : ∀ {i j : Fin 6}, i ≠ j →
      ((w, i) : StageHandle (n + 1)) ≠ (w, j) := fun h heq => h (congrArg Prod.snd heq)
  let s₁ : GropeGroup := ⁅x 0, x 1⁆ * ⁅x 2, x 3⁆
  let s₂ : GropeGroup := ⁅x 4, x 0⁆ * ⁅x 1, x 2⁆
  let s₃ : GropeGroup := ⁅x 2, x 1⁆ * ⁅x 0 * x 4 * (x 0)⁻¹, x 5 * (x 0)⁻¹⁆
  have hs₁ : s₁ ∈ S := by
    obtain ⟨α, h0, h1, h2, h3, _⟩ := fourAssign_spec (n + 1) (w, 0) (w, 1) (w, 2) (w, 3)
      (child_ne (by omega)) (child_ne (by omega)) (child_ne (by omega))
      (child_ne (by omega)) (child_ne (by omega)) (child_ne (by omega)) t₁ t₂ t₃ t₄
    refine hasCommLenTwo_of_maps_to_z (isCommProd_two _ _ _ _) (extendStageHom (n + 1) α) ?_
    simp only [s₁, map_mul, map_commutatorElement, hx, h0, h1, h2, h3, htz]
  have hs₂ : s₂ ∈ S := by
    obtain ⟨α, h4, h0, h1, h2, _⟩ := fourAssign_spec (n + 1) (w, 4) (w, 0) (w, 1) (w, 2)
      (child_ne (by omega)) (child_ne (by omega)) (child_ne (by omega))
      (child_ne (by omega)) (child_ne (by omega)) (child_ne (by omega)) t₁ t₂ t₃ t₄
    refine hasCommLenTwo_of_maps_to_z (isCommProd_two _ _ _ _) (extendStageHom (n + 1) α) ?_
    simp only [s₂, map_mul, map_commutatorElement, hx, h4, h0, h1, h2, htz]
  have hs₃ : s₃ ∈ S := by
    obtain ⟨α, h2, h1, h4, h5, hrest⟩ := fourAssign_spec (n + 1) (w, 2) (w, 1) (w, 4) (w, 5)
      (child_ne (by omega)) (child_ne (by omega)) (child_ne (by omega))
      (child_ne (by omega)) (child_ne (by omega)) (child_ne (by omega)) t₁ t₂ t₃ t₄
    have h0 : α (w, 0) = 1 := hrest (w, 0)
      (child_ne (by omega)) (child_ne (by omega)) (child_ne (by omega)) (child_ne (by omega))
    refine hasCommLenTwo_of_maps_to_z (isCommProd_two _ _ _ _) (extendStageHom (n + 1) α) ?_
    simp only [s₃, map_mul, map_inv, map_commutatorElement, hx,
      h0, h1, h2, h4, h5, one_mul, inv_one, mul_one, htz]
  have hprod : (PresentedGroup.of ⟨n, w⟩ : GropeGroup) = s₁ * (s₂ * s₃) := by
    rw [grope_of_eq_boundary n w]
    change ⁅x 0, x 1⁆ * ⁅x 2, x 3⁆ * ⁅x 4, x 5⁆ = s₁ * (s₂ * s₃)
    dsimp only [s₁, s₂, s₃]
    rw [comm_factor_identity]
  rw [hprod]
  exact (Subgroup.closure S).mul_mem (Subgroup.subset_closure hs₁)
    ((Subgroup.closure S).mul_mem (Subgroup.subset_closure hs₂) (Subgroup.subset_closure hs₃))

end Mo394531Proof

theorem OMA.solution : type_of% @OMA.S_mo_394531.main :=
  Mo394531Proof.exists_generating_set_commLen_two
