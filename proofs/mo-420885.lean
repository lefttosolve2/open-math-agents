import OMAStatements.S_mo_420885
import Mathlib

-- Proof of pending statement mo-420885 (pull request 137752), verified faithful against
-- MathOverflow 420885: transfer-matrix distribution/mean/variance of binary subset-product
-- collisions, union bound, explicit k=2 formulas, rankRec for ZeroPairs T, |GL_n(F)|, and
-- uniform pairwise match count over GL_n(F).

open Finset OMA.S_mo_420885.SubsetProductTransfer OMA.S_mo_420885.MatrixCollisionCounts
  OMA.S_mo_420885.SubsetGroup
open scoped BigOperators

namespace Mo420885Proof

-- ============================================================
-- Part 1: Transfer matrix for hits distribution, mean, variance
-- ============================================================

def finSnocEquiv (α : Type*) (k : ℕ) : (Fin (k + 1) → α) ≃ (Fin k → α) × α where
  toFun f := (Fin.init f, f (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := Fin.snoc_init_self f
  right_inv p := Prod.ext (by ext i; simp [Fin.init_snoc]) (by simp [Fin.snoc_last])

def profileOf {A : Type*} [Monoid A] [Fintype A] [DecidableEq A] {k : ℕ}
    (a : Fin k → A) : Profile A :=
  fun z => cap (multiplicity a z)

lemma cap_add_cap (x y : ℕ) : cap ((cap x).val + (cap y).val) = cap (x + y) := by
  ext; simp [cap]; omega

lemma cap_add_left (x y : ℕ) : cap ((cap x).val + y) = cap (x + y) := by
  ext; simp [cap]; omega

lemma cap_sum_cap {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    cap (∑ i ∈ s, (cap (f i)).val) = cap (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [cap]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ← cap_add_cap, ih]
    ext; simp [cap]; omega

lemma multiplicity_zero {A : Type*} [Monoid A] [Fintype A] [DecidableEq A]
    (a : Fin 0 → A) (z : A) :
    OMA.S_mo_420885.SubsetProductTransfer.multiplicity a z = if z = 1 then 1 else 0 := by
  unfold OMA.S_mo_420885.SubsetProductTransfer.multiplicity
  have h1 : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
    ext w
    exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim w Fin.elim0), fun _ => Finset.mem_univ w⟩
  rw [h1, Finset.sum_singleton]
  simp [wordProduct, eq_comm]

lemma profileOf_zero {A : Type*} [Monoid A] [Fintype A] [DecidableEq A]
    (a : Fin 0 → A) : profileOf a = empty A := by
  ext z
  simp [profileOf, empty, multiplicity_zero, cap]
  split_ifs <;> rfl

lemma multiplicity_succ {A : Type*} [Monoid A] [Fintype A] [DecidableEq A]
    {k : ℕ} (a : Fin (k + 1) → A) (z : A) :
    OMA.S_mo_420885.SubsetProductTransfer.multiplicity a z =
      OMA.S_mo_420885.SubsetProductTransfer.multiplicity (Fin.init a) z +
      ∑ b ∈ univ.filter (fun b : A => b * a (Fin.last k) = z),
        OMA.S_mo_420885.SubsetProductTransfer.multiplicity (Fin.init a) b := by
  unfold OMA.S_mo_420885.SubsetProductTransfer.multiplicity
  rw [Fintype.sum_equiv (finSnocEquiv Bool k) _
    (fun p : (Fin k → Bool) × Bool =>
      if wordProduct a (Fin.snoc p.1 p.2) = z then 1 else 0)
    (fun w => by
      change (if wordProduct a w = z then 1 else 0) =
        if wordProduct a (Fin.snoc (Fin.init w) (w (Fin.last k))) = z then 1 else 0
      rw [Fin.snoc_init_self])]
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  have hfalse : ∀ w₀ : Fin k → Bool,
      wordProduct a (Fin.snoc w₀ false) = wordProduct (Fin.init a) w₀ := by
    intro w₀
    simp [wordProduct, Fin.init_snoc, Fin.snoc_last]
  have htrue : ∀ w₀ : Fin k → Bool,
      wordProduct a (Fin.snoc w₀ true) = wordProduct (Fin.init a) w₀ * a (Fin.last k) := by
    intro w₀
    simp [wordProduct, Fin.init_snoc, Fin.snoc_last]
  simp_rw [hfalse, htrue]
  rw [add_comm]
  congr 1
  have hfib : (∑ w₀ : Fin k → Bool,
      if wordProduct (Fin.init a) w₀ * a (Fin.last k) = z then (1 : ℕ) else 0) =
      ∑ b : A, ∑ w₀ ∈ univ.filter (fun w₀ : Fin k → Bool => wordProduct (Fin.init a) w₀ = b),
        if wordProduct (Fin.init a) w₀ * a (Fin.last k) = z then 1 else 0 := by
    rw [Finset.sum_fiberwise_of_maps_to (g := fun w₀ => wordProduct (Fin.init a) w₀)
      (fun _ _ => mem_univ _)]
  rw [hfib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b * a (Fin.last k) = z
  · rw [if_pos hb]
    have hinner : ∀ w₀ ∈ univ.filter (fun w₀ : Fin k → Bool => wordProduct (Fin.init a) w₀ = b),
        (if wordProduct (Fin.init a) w₀ * a (Fin.last k) = z then (1 : ℕ) else 0) = 1 := by
      intro w₀ hw₀
      rw [(Finset.mem_filter.mp hw₀).2, if_pos hb]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.sum_boole, Nat.cast_id]
  · rw [if_neg hb]
    refine Finset.sum_eq_zero fun w₀ hw₀ => ?_
    rw [(Finset.mem_filter.mp hw₀).2, if_neg hb]

lemma profileOf_succ {A : Type*} [Monoid A] [Fintype A] [DecidableEq A]
    {k : ℕ} (a : Fin (k + 1) → A) :
    profileOf a = advance (profileOf (Fin.init a)) (a (Fin.last k)) := by
  funext z
  dsimp [profileOf, advance]
  rw [multiplicity_succ]
  have h1 := cap_sum_cap (univ.filter (fun b : A => b * a (Fin.last k) = z))
    (fun b => multiplicity (Fin.init a) b)
  rw [← cap_add_cap (multiplicity (Fin.init a) z), ← h1, cap_add_cap, ← cap_add_left]

lemma weight_eq_card {A : Type*} [Monoid A] [Fintype A] [DecidableEq A] :
    ∀ (k : ℕ) (c : Profile A),
      weight k c = (univ.filter (fun a : Fin k → A => profileOf a = c)).card
  | 0, c => by
    unfold weight
    have h1 : (Finset.univ : Finset (Fin 0 → A)) = {Fin.elim0} := by
      ext a
      exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim a Fin.elim0), fun _ => Finset.mem_univ a⟩
    rw [h1, Finset.filter_singleton, profileOf_zero]
    split_ifs <;> simp
  | k + 1, c => by
    unfold weight
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Fintype.sum_equiv (finSnocEquiv A k) _
      (fun p : (Fin k → A) × A => if profileOf (Fin.snoc p.1 p.2) = c then 1 else 0)
      (fun a => by
        change (if profileOf a = c then 1 else 0) =
          if profileOf (Fin.snoc (Fin.init a) (a (Fin.last k))) = c then 1 else 0
        rw [Fin.snoc_init_self])]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ (a' : Fin k → A) (s : A),
        profileOf (Fin.snoc a' s) = advance (profileOf a') s := by
      intro a' s
      rw [profileOf_succ, Fin.init_snoc, Fin.snoc_last]
    simp_rw [hstep]
    rw [← Finset.sum_fiberwise_of_maps_to (g := profileOf) (t := Finset.univ)
      (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hconst : ∀ a' ∈ univ.filter (fun a' : Fin k → A => profileOf a' = b),
        (∑ s : A, if advance (profileOf a') s = c then (1 : ℕ) else 0) = transition b c := by
      intro a' ha'
      rw [(Finset.mem_filter.mp ha').2]
      rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, weight_eq_card k b]

lemma stateHits_profileOf {A : Type*} [Monoid A] [Fintype A] [DecidableEq A]
    {k : ℕ} (a : Fin k → A) : stateHits (profileOf a) = hits a := by
  unfold stateHits hits profileOf
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, cap]
  change min 2 (multiplicity a z) = 2 ↔ 2 ≤ multiplicity a z
  omega

lemma sum_fun_hits {A : Type*} [Monoid A] [Fintype A] [DecidableEq A]
    (k : ℕ) (Φ : ℕ → ℚ) :
    (∑ a : Fin k → A, Φ (hits a)) =
      ∑ c : Profile A, (weight k c : ℚ) * Φ (stateHits c) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := profileOf) (t := Finset.univ)
    (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hconst : ∀ a ∈ univ.filter (fun a : Fin k → A => profileOf a = c),
      Φ (hits a) = Φ (stateHits c) := by
    intro a ha
    rw [← stateHits_profileOf a, (Finset.mem_filter.mp ha).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, weight_eq_card k c]

-- ============================================================
-- Part 2: Union bound for hits < |A|
-- ============================================================

lemma wordProduct_false {A : Type*} [Monoid A] :
    ∀ {k : ℕ} (a : Fin k → A), wordProduct a (fun _ => false) = 1
  | 0, _ => rfl
  | k + 1, a => by
    unfold wordProduct
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact wordProduct_false (Fin.init a)

lemma wordProduct_single {A : Type*} [Monoid A] :
    ∀ {k : ℕ} (a : Fin k → A) (i : Fin k),
      wordProduct a (fun j => decide (j = i)) = a i
  | 0, _, i => Fin.elim0 i
  | k + 1, a, i => by
    refine Fin.lastCases ?_ ?_ i
    · have hinit : Fin.init (fun j : Fin (k + 1) => decide (j = Fin.last k)) = (fun _ => false) := by
        ext j; simp [Fin.init, (Fin.castSucc_lt_last j).ne]
      change (if decide (Fin.last k = Fin.last k) then
        wordProduct (Fin.init a) (Fin.init (fun j => decide (j = Fin.last k))) * a (Fin.last k)
        else _) = a (Fin.last k)
      rw [decide_eq_true rfl, if_pos rfl, hinit, wordProduct_false, one_mul]
    · intro j
      have hne : Fin.last k ≠ j.castSucc := (Fin.castSucc_lt_last j).ne.symm
      have hinit : Fin.init (fun m : Fin (k + 1) => decide (m = j.castSucc)) =
          (fun m : Fin k => decide (m = j)) := by
        ext m; simp [Fin.init, Fin.castSucc_inj]
      change (if decide (Fin.last k = j.castSucc) then _
        else wordProduct (Fin.init a) (Fin.init (fun m => decide (m = j.castSucc)))) = a j.castSucc
      rw [decide_eq_false hne, if_neg Bool.false_ne_true, hinit, wordProduct_single (Fin.init a) j]
      rfl

lemma wordProduct_pair {A : Type*} [Monoid A] :
    ∀ {k : ℕ} (a : Fin k → A) (i₁ i₂ : Fin k), i₁ ≠ i₂ → a i₁ = 1 →
      wordProduct a (fun j => decide (j = i₁ ∨ j = i₂)) = a i₂
  | 0, _, i₁, _, _, _ => Fin.elim0 i₁
  | k + 1, a, i₁, i₂, hne, h1 => by
    revert hne h1
    refine Fin.lastCases ?_ ?_ i₁
    · intro hne h1
      refine Fin.lastCases (fun h => absurd rfl h) (fun j₂ hne' h1' => ?_) i₂ hne h1
      have hinit : Fin.init (fun m : Fin (k + 1) => decide (m = Fin.last k ∨ m = j₂.castSucc)) =
          (fun m : Fin k => decide (m = j₂)) := by
        ext m; simp [Fin.init, (Fin.castSucc_lt_last m).ne, Fin.castSucc_inj]
      change (if decide (Fin.last k = Fin.last k ∨ Fin.last k = j₂.castSucc) then
        wordProduct (Fin.init a) (Fin.init (fun m => decide (m = Fin.last k ∨ m = j₂.castSucc))) * a (Fin.last k)
        else _) = a j₂.castSucc
      rw [decide_eq_true (Or.inl rfl), if_pos rfl, hinit, wordProduct_single (Fin.init a) j₂, h1', mul_one]
      rfl
    · intro j₁ hne h1
      refine Fin.lastCases (fun hne' h1' => ?_) (fun j₂ hne' h1' => ?_) i₂ hne h1
      · have hinit : Fin.init (fun m : Fin (k + 1) => decide (m = j₁.castSucc ∨ m = Fin.last k)) =
            (fun m : Fin k => decide (m = j₁)) := by
          ext m; simp [Fin.init, (Fin.castSucc_lt_last m).ne, Fin.castSucc_inj]
        change (if decide (Fin.last k = j₁.castSucc ∨ Fin.last k = Fin.last k) then
          wordProduct (Fin.init a) (Fin.init (fun m => decide (m = j₁.castSucc ∨ m = Fin.last k))) * a (Fin.last k)
          else _) = a (Fin.last k)
        rw [decide_eq_true (Or.inr rfl), if_pos rfl, hinit, wordProduct_single (Fin.init a) j₁]
        change a j₁.castSucc * a (Fin.last k) = a (Fin.last k)
        rw [h1', one_mul]
      · have hne1 : Fin.last k ≠ j₁.castSucc := (Fin.castSucc_lt_last j₁).ne.symm
        have hne2 : Fin.last k ≠ j₂.castSucc := (Fin.castSucc_lt_last j₂).ne.symm
        have hinit : Fin.init (fun m : Fin (k + 1) => decide (m = j₁.castSucc ∨ m = j₂.castSucc)) =
            (fun m : Fin k => decide (m = j₁ ∨ m = j₂)) := by
          ext m; simp [Fin.init, Fin.castSucc_inj]
        change (if decide (Fin.last k = j₁.castSucc ∨ Fin.last k = j₂.castSucc) then _
          else wordProduct (Fin.init a) (Fin.init (fun m => decide (m = j₁.castSucc ∨ m = j₂.castSucc)))) =
          a j₂.castSucc
        rw [decide_eq_false (not_or.mpr ⟨hne1, hne2⟩), if_neg Bool.false_ne_true, hinit]
        have hjne : j₁ ≠ j₂ := fun h => hne' (congrArg Fin.castSucc h)
        exact wordProduct_pair (Fin.init a) j₁ j₂ hjne h1'

lemma hits_eq_card_of_surjective {A : Type*} [Monoid A] [Fintype A] [DecidableEq A]
    {k : ℕ} (hk : 0 < k) {a : Fin k → A} (hsurj : Function.Surjective a) :
    hits a = Fintype.card A := by
  unfold hits
  suffices hall : ∀ z : A, 2 ≤ multiplicity a z by
    have hfilt : univ.filter (fun z : A => 2 ≤ multiplicity a z) = univ :=
      Finset.filter_true_of_mem fun z _ => hall z
    rw [hfilt, Finset.card_univ]
  intro z
  obtain ⟨i₁, hi₁⟩ := hsurj 1
  by_cases hz1 : z = 1
  · subst hz1
    let w1 : Fin k → Bool := fun _ => false
    let w2 : Fin k → Bool := fun j => decide (j = i₁)
    have hne : w1 ≠ w2 := fun h => by
      have := congrFun h i₁
      simp [w1, w2] at this
    have hle : ({w1, w2} : Finset (Fin k → Bool)).card ≤
        OMA.S_mo_420885.SubsetProductTransfer.multiplicity a 1 := by
      unfold OMA.S_mo_420885.SubsetProductTransfer.multiplicity
      rw [← Finset.card_filter]
      refine Finset.card_le_card ?_
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw with rfl | rfl
      · exact wordProduct_false a
      · rw [wordProduct_single, hi₁]
    rw [Finset.card_pair hne] at hle
    exact hle
  · obtain ⟨i₂, hi₂⟩ := hsurj z
    have hi_ne : i₁ ≠ i₂ := fun h => hz1 (by rw [← hi₂, ← h, hi₁])
    let w1 : Fin k → Bool := fun j => decide (j = i₂)
    let w2 : Fin k → Bool := fun j => decide (j = i₁ ∨ j = i₂)
    have hne : w1 ≠ w2 := fun h => by
      have := congrFun h i₁
      simp [w1, w2, hi_ne] at this
    have hle : ({w1, w2} : Finset (Fin k → Bool)).card ≤
        OMA.S_mo_420885.SubsetProductTransfer.multiplicity a z := by
      unfold OMA.S_mo_420885.SubsetProductTransfer.multiplicity
      rw [← Finset.card_filter]
      refine Finset.card_le_card ?_
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw with rfl | rfl
      · rw [wordProduct_single, hi₂]
      · rw [wordProduct_pair a i₁ i₂ hi_ne hi₁, hi₂]
    rw [Finset.card_pair hne] at hle
    exact hle

lemma union_bound_hits {A : Type*} [Monoid A] [Fintype A] [DecidableEq A] (k : ℕ) :
    ((univ.filter (fun a : Fin k → A => hits a < Fintype.card A)).card : ℚ) /
      (Fintype.card A : ℚ) ^ k ≤
      (Fintype.card A : ℚ) * (1 - 1 / (Fintype.card A : ℚ)) ^ k := by
  have hcard_pos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard_q : (0 : ℚ) < (Fintype.card A : ℚ) := Nat.cast_pos.mpr hcard_pos
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp only [pow_zero, div_one, mul_one]
    have hle : (univ.filter (fun a : Fin 0 → A => hits a < Fintype.card A)).card ≤ 1 := by
      calc _ ≤ (Finset.univ : Finset (Fin 0 → A)).card := Finset.card_filter_le _ _
        _ = 1 := by simp
    have h1 : (1 : ℚ) ≤ (Fintype.card A : ℚ) := by exact_mod_cast hcard_pos
    have h2 : ((univ.filter (fun a : Fin 0 → A => hits a < Fintype.card A)).card : ℚ) ≤ 1 := by
      exact_mod_cast hle
    linarith
  · have hsub : univ.filter (fun a : Fin k → A => hits a < Fintype.card A) ⊆
        Finset.univ.biUnion (fun z : A => univ.filter (fun a : Fin k → A => ∀ i : Fin k, a i ≠ z)) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hnsurj : ¬ Function.Surjective a := fun hs =>
        (ne_of_lt ha) (hits_eq_card_of_surjective hk hs)
      simp only [Function.Surjective, not_forall, not_exists] at hnsurj
      obtain ⟨z, hz⟩ := hnsurj
      exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ z, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hz⟩⟩
    have hcard_miss : ∀ z : A,
        (univ.filter (fun a : Fin k → A => ∀ i : Fin k, a i ≠ z)).card =
          (Fintype.card A - 1) ^ k := by
      intro z
      let e : {a : Fin k → A // ∀ i : Fin k, a i ≠ z} ≃ (Fin k → {x : A // x ≠ z}) :=
        { toFun := fun a i => ⟨a.1 i, a.2 i⟩
          invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hnat : (univ.filter (fun a : Fin k → A => hits a < Fintype.card A)).card ≤
        Fintype.card A * (Fintype.card A - 1) ^ k := by
      calc
        (univ.filter (fun a : Fin k → A => hits a < Fintype.card A)).card
            ≤ (Finset.univ.biUnion
                (fun z : A => univ.filter (fun a : Fin k → A => ∀ i : Fin k, a i ≠ z))).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ z : A, (univ.filter (fun a : Fin k → A => ∀ i : Fin k, a i ≠ z)).card :=
              Finset.card_biUnion_le
        _ = Fintype.card A * (Fintype.card A - 1) ^ k := by
              simp_rw [hcard_miss, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hrat : ((univ.filter (fun a : Fin k → A => hits a < Fintype.card A)).card : ℚ) ≤
        (Fintype.card A : ℚ) * ((Fintype.card A - 1 : ℕ) : ℚ) ^ k := by
      exact_mod_cast hnat
    have hcast : ((Fintype.card A - 1 : ℕ) : ℚ) / (Fintype.card A : ℚ) =
        1 - 1 / (Fintype.card A : ℚ) := by
      rw [Nat.cast_sub hcard_pos, Nat.cast_one]
      field_simp [hcard_q.ne']
    rw [div_le_iff₀ (pow_pos hcard_q k)]
    have hrhs : (Fintype.card A : ℚ) * (1 - 1 / (Fintype.card A : ℚ)) ^ k * (Fintype.card A : ℚ) ^ k =
        (Fintype.card A : ℚ) * ((Fintype.card A - 1 : ℕ) : ℚ) ^ k := by
      rw [← hcast, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_pos hcard_q k).ne']
    linarith

-- ============================================================
-- Part 3: Explicit k = 2 mean and variance
-- ============================================================

def fin2Equiv (A : Type*) : (Fin 2 → A) ≃ A × A where
  toFun a := (a 0, a 1)
  invFun p := ![p.1, p.2]
  left_inv a := by ext i; fin_cases i <;> rfl
  right_inv p := rfl

lemma multiplicity_fin2 {A : Type*} [Monoid A] [Fintype A] [DecidableEq A]
    (x y z : A) :
    multiplicity (![x, y] : Fin 2 → A) z =
      (if (1 : A) = z then 1 else 0) + (if x = z then 1 else 0) +
      (if y = z then 1 else 0) + (if x * y = z then 1 else 0) := by
  unfold OMA.S_mo_420885.SubsetProductTransfer.multiplicity
  rw [Fintype.sum_equiv (fin2Equiv Bool) _
    (fun p : Bool × Bool => if wordProduct (![x, y] : Fin 2 → A) ![p.1, p.2] = z then 1 else 0)
    (fun w => by
      have hw : ![w 0, w 1] = w := (fin2Equiv Bool).left_inv w
      change (if wordProduct (![x, y] : Fin 2 → A) w = z then 1 else 0) =
        if wordProduct (![x, y] : Fin 2 → A) ![w 0, w 1] = z then 1 else 0
      rw [hw])]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have h00 : wordProduct (![x, y] : Fin 2 → A) ![false, false] = 1 := by
    simp [wordProduct, Fin.init, Fin.last]
  have h10 : wordProduct (![x, y] : Fin 2 → A) ![true, false] = x := by
    simp [wordProduct, Fin.init, Fin.last]
  have h01 : wordProduct (![x, y] : Fin 2 → A) ![false, true] = y := by
    simp [wordProduct, Fin.init, Fin.last]
  have h11 : wordProduct (![x, y] : Fin 2 → A) ![true, true] = x * y := by
    simp [wordProduct, Fin.init, Fin.last]
  rw [h00, h10, h01, h11]
  omega

lemma hits_fin2_le_two {A : Type*} [Monoid A] [Fintype A] [DecidableEq A] (x y : A) :
    hits (![x, y] : Fin 2 → A) ≤ 2 := by
  have hsum : ∑ z : A, multiplicity (![x, y] : Fin 2 → A) z = 4 := by
    simp_rw [multiplicity_fin2]
    simp [Finset.sum_add_distrib]
  have hle : 2 * hits (![x, y] : Fin 2 → A) ≤ ∑ z : A, multiplicity (![x, y] : Fin 2 → A) z := by
    unfold hits
    calc
      2 * (univ.filter (fun z : A => 2 ≤ multiplicity (![x, y] : Fin 2 → A) z)).card
          = ∑ _z ∈ univ.filter (fun z : A => 2 ≤ multiplicity (![x, y] : Fin 2 → A) z), 2 := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ z ∈ univ.filter (fun z : A => 2 ≤ multiplicity (![x, y] : Fin 2 → A) z),
              multiplicity (![x, y] : Fin 2 → A) z :=
            Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp hz).2
      _ ≤ ∑ z : A, multiplicity (![x, y] : Fin 2 → A) z :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  omega

lemma hits_fin2_ge_one_iff {A : Type*} [Monoid A] [Fintype A] [DecidableEq A] (x y : A) :
    1 ≤ hits (![x, y] : Fin 2 → A) ↔
      x = 1 ∨ y = 1 ∨ x = y ∨ x * y = 1 ∨ x * y = x ∨ x * y = y := by
  unfold hits
  rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero, Finset.filter_nonempty_iff]
  constructor
  · rintro ⟨z, _, hz⟩
    rw [multiplicity_fin2] at hz
    by_cases h1 : (1 : A) = z
    · by_cases h2 : x = z
      · exact Or.inl (h2.trans h1.symm)
      · by_cases h3 : y = z
        · exact Or.inr (Or.inl (h3.trans h1.symm))
        · by_cases h4 : x * y = z
          · exact Or.inr (Or.inr (Or.inr (Or.inl (h4.trans h1.symm))))
          · rw [if_pos h1, if_neg h2, if_neg h3, if_neg h4] at hz; omega
    · by_cases h2 : x = z
      · by_cases h3 : y = z
        · exact Or.inr (Or.inr (Or.inl (h2.trans h3.symm)))
        · by_cases h4 : x * y = z
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h4.trans h2.symm)))))
          · rw [if_neg h1, if_pos h2, if_neg h3, if_neg h4] at hz; omega
      · by_cases h3 : y = z
        · by_cases h4 : x * y = z
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h4.trans h3.symm)))))
          · rw [if_neg h1, if_neg h2, if_pos h3, if_neg h4] at hz; omega
        · by_cases h4 : x * y = z
          · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4] at hz; omega
          · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4] at hz; omega
  · rintro (rfl | rfl | rfl | h | h | h)
    · refine ⟨1, mem_univ _, ?_⟩; rw [multiplicity_fin2]; simp only [one_mul, ↓reduceIte]; split_ifs <;> omega
    · refine ⟨1, mem_univ _, ?_⟩; rw [multiplicity_fin2]; simp only [mul_one, ↓reduceIte]; split_ifs <;> omega
    · refine ⟨x, mem_univ _, ?_⟩; rw [multiplicity_fin2]; simp only [↓reduceIte]; split_ifs <;> omega
    · refine ⟨1, mem_univ _, ?_⟩; rw [multiplicity_fin2, h]; simp only [↓reduceIte]; split_ifs <;> omega
    · refine ⟨x, mem_univ _, ?_⟩; rw [multiplicity_fin2, h]; simp only [↓reduceIte]; split_ifs <;> omega
    · refine ⟨y, mem_univ _, ?_⟩; rw [multiplicity_fin2, h]; simp only [↓reduceIte]; split_ifs <;> omega

lemma hits_fin2_eq_two_iff {A : Type*} [Monoid A] [Fintype A] [DecidableEq A] (x y : A) :
    hits (![x, y] : Fin 2 → A) = 2 ↔
      (x = 1 ∧ y ≠ 1) ∨ (y = 1 ∧ x ≠ 1) ∨ (x = y ∧ x * y = 1 ∧ x ≠ 1) := by
  unfold hits
  constructor
  · intro hcard
    rcases Finset.card_eq_two.mp hcard with ⟨u, v, huv, hset⟩
    have hu : 2 ≤ multiplicity (![x, y] : Fin 2 → A) u := by
      have : u ∈ univ.filter (fun z : A => 2 ≤ multiplicity (![x, y] : Fin 2 → A) z) := by
        rw [hset]; simp
      exact (Finset.mem_filter.mp this).2
    have hv : 2 ≤ multiplicity (![x, y] : Fin 2 → A) v := by
      have : v ∈ univ.filter (fun z : A => 2 ≤ multiplicity (![x, y] : Fin 2 → A) z) := by
        rw [hset]; simp
      exact (Finset.mem_filter.mp this).2
    rw [multiplicity_fin2] at hu hv
    by_cases hx1 : x = 1
    · by_cases hy1 : y = 1
      · subst hx1; subst hy1
        have hu1 : u = 1 := by
          by_contra h
          simp [Ne.symm h] at hu
        have hv1 : v = 1 := by
          by_contra h
          simp [Ne.symm h] at hv
        exact absurd (hu1.trans hv1.symm) huv
      · exact Or.inl ⟨hx1, hy1⟩
    · by_cases hy1 : y = 1
      · exact Or.inr (Or.inl ⟨hy1, hx1⟩)
      · have hpair : ∀ a : A, (if a = u then 1 else 0) + (if a = v then 1 else 0) ≤ 1 := by
          intro a
          by_cases hau : a = u
          · subst hau; simp [huv]
          · by_cases hav : a = v
            · subst hav; simp [huv.symm]
            · simp [hau, hav]
        have hsum4 : ((if (1 : A) = u then 1 else 0) + (if (1 : A) = v then 1 else 0)) +
            ((if x = u then 1 else 0) + (if x = v then 1 else 0)) +
            ((if y = u then 1 else 0) + (if y = v then 1 else 0)) +
            ((if x * y = u then 1 else 0) + (if x * y = v then 1 else 0)) ≥ 4 := by omega
        have h1 := hpair 1; have h2 := hpair x; have h3 := hpair y; have h4 := hpair (x * y)
        have heq1 : (if (1 : A) = u then 1 else 0) + (if (1 : A) = v then 1 else 0) = 1 := by omega
        have heq2 : (if x = u then 1 else 0) + (if x = v then 1 else 0) = 1 := by omega
        have heq3 : (if y = u then 1 else 0) + (if y = v then 1 else 0) = 1 := by omega
        have hof : ∀ a : A, (if a = u then 1 else 0) + (if a = v then 1 else 0) = 1 → a = u ∨ a = v := by
          intro a ha; by_cases hau : a = u
          · exact Or.inl hau
          · by_cases hav : a = v
            · exact Or.inr hav
            · simp [hau, hav] at ha
        have h1uv : (1 : A) = u ∨ (1 : A) = v := hof 1 heq1
        have hxuv : x = u ∨ x = v := hof x heq2
        have hyuv : y = u ∨ y = v := hof y heq3
        rcases h1uv with h1u | h1v
        · have hxv : x = v := hxuv.resolve_left (fun h => hx1 (h.trans h1u.symm))
          have hyv : y = v := hyuv.resolve_left (fun h => hy1 (h.trans h1u.symm))
          have hxy1 : x * y = 1 := by
            by_contra hxy
            have hxyu : x * y ≠ u := fun h => hxy (h.trans h1u.symm)
            have hxu : x ≠ u := fun h => hx1 (h.trans h1u.symm)
            have hyu : y ≠ u := fun h => hy1 (h.trans h1u.symm)
            simp [h1u, hxu, hyu, hxyu] at hu
          exact Or.inr (Or.inr ⟨hxv.trans hyv.symm, hxy1, hx1⟩)
        · have hxu : x = u := hxuv.resolve_right (fun h => hx1 (h.trans h1v.symm))
          have hyu : y = u := hyuv.resolve_right (fun h => hy1 (h.trans h1v.symm))
          have hxy1 : x * y = 1 := by
            by_contra hxy
            have hxyv : x * y ≠ v := fun h => hxy (h.trans h1v.symm)
            have hxv : x ≠ v := fun h => hx1 (h.trans h1v.symm)
            have hyv : y ≠ v := fun h => hy1 (h.trans h1v.symm)
            simp [h1v, hxv, hyv, hxyv] at hv
          exact Or.inr (Or.inr ⟨hxu.trans hyu.symm, hxy1, hx1⟩)
  · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩ | ⟨rfl, hsq, hx⟩)
    · have hset : univ.filter (fun z : A => 2 ≤ multiplicity (![1, y] : Fin 2 → A) z) = {1, y} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, multiplicity_fin2, one_mul]
        rcases eq_or_ne z 1 with rfl | hz1
        · simp [hy, hy.symm]
        · rcases eq_or_ne z y with rfl | hzy
          · simp [hy, hy.symm]
          · simp [hz1, hzy, hz1.symm, hzy.symm]
      rw [hset, Finset.card_pair (Ne.symm hy)]
    · have hset : univ.filter (fun z : A => 2 ≤ multiplicity (![x, 1] : Fin 2 → A) z) = {1, x} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, multiplicity_fin2, mul_one]
        rcases eq_or_ne z 1 with rfl | hz1
        · simp [hx, hx.symm]
        · rcases eq_or_ne z x with rfl | hzx
          · simp [hx, hx.symm]
          · simp [hz1, hzx, hz1.symm, hzx.symm]
      rw [hset, Finset.card_pair (Ne.symm hx)]
    · have hset : univ.filter (fun z : A => 2 ≤ multiplicity (![x, x] : Fin 2 → A) z) = {1, x} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, multiplicity_fin2, hsq]
        rcases eq_or_ne z 1 with rfl | hz1
        · simp [hx, hx.symm]
        · rcases eq_or_ne z x with rfl | hzx
          · simp [hx, hx.symm]
          · simp [hz1, hzx, hz1.symm, hzx.symm]
      rw [hset, Finset.card_pair (Ne.symm hx)]

lemma mat_mul_eq_one_comm {F : Type*} [Field F] {n : ℕ} {A B : Mat F n}
    (h : A * B = 1) : B * A = 1 := by
  have hsurj : Function.Surjective A.mulVecLin := fun y =>
    ⟨B.mulVecLin y, by simp [Matrix.mulVec_mulVec, h]⟩
  have hinj : Function.Injective A.mulVecLin := LinearMap.injective_iff_surjective.mpr hsurj
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  apply hinj
  change Matrix.mulVec A (Matrix.mulVec (B * A) v) = Matrix.mulVec A (Matrix.mulVec 1 v)
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h, Matrix.one_mul, Matrix.one_mulVec]

lemma card_mat_eq {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    Fintype.card (Mat F n) = Fintype.card F ^ (n * n) := by
  let e : Mat F n ≃ (Fin n → Fin n → F) :=
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, pow_mul]

lemma card_ne_one_rat {A : Type*} [Monoid A] [Fintype A] [DecidableEq A] :
    ((univ.filter fun x : A => x ≠ 1).card : ℚ) = (Fintype.card A : ℚ) - 1 := by
  have hadd : (univ.filter fun x : A => x ≠ 1).card + 1 = Fintype.card A := by
    have h1 : (univ.filter fun x : A => x = (1 : A)).card = 1 := by
      rw [show (univ.filter fun x : A => x = (1 : A)) = {1} by ext x; simp]
      exact Finset.card_singleton 1
    rw [← h1, add_comm, Finset.card_filter_add_card_filter_not]
    exact Finset.card_univ
  have hq : ((univ.filter fun x : A => x ≠ 1).card : ℚ) + 1 = (Fintype.card A : ℚ) := by
    exact_mod_cast hadd
  linarith

lemma card_D_ne1_rat (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    ((univ.filter fun x : Mat F n => x * x = x ∧ x ≠ 1).card : ℚ) = (D F n : ℚ) - 1 := by
  classical
  have hD_eq : (D F n : ℚ) = ((univ.filter fun x : Mat F n => x * x = x).card : ℚ) := by
    unfold D; rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  have hadd : (univ.filter fun x : Mat F n => x * x = x ∧ x ≠ 1).card + 1 =
      (univ.filter fun x : Mat F n => x * x = x).card := by
    have h1 : (univ.filter fun x : Mat F n => x * x = x) =
        insert 1 (univ.filter fun x : Mat F n => x * x = x ∧ x ≠ 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hx : x = 1
      · subst hx; simp
      · simp [hx]
    rw [h1, Finset.card_insert_of_notMem (by simp)]
  have hq : ((univ.filter fun x : Mat F n => x * x = x ∧ x ≠ 1).card : ℚ) + 1 =
      ((univ.filter fun x : Mat F n => x * x = x).card : ℚ) := by exact_mod_cast hadd
  linarith [hD_eq]

lemma card_J_ne1_rat (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    ((univ.filter fun x : Mat F n => x * x = 1 ∧ x ≠ 1).card : ℚ) = (J F n : ℚ) - 1 := by
  classical
  have hJ_eq : (J F n : ℚ) = ((univ.filter fun x : Mat F n => x * x = 1).card : ℚ) := by
    unfold J; rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  have hadd : (univ.filter fun x : Mat F n => x * x = 1 ∧ x ≠ 1).card + 1 =
      (univ.filter fun x : Mat F n => x * x = 1).card := by
    have h1 : (univ.filter fun x : Mat F n => x * x = 1) =
        insert 1 (univ.filter fun x : Mat F n => x * x = 1 ∧ x ≠ 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hx : x = 1
      · subst hx; simp
      · simp [hx]
    rw [h1, Finset.card_insert_of_notMem (by simp)]
  have hq : ((univ.filter fun x : Mat F n => x * x = 1 ∧ x ≠ 1).card : ℚ) + 1 =
      ((univ.filter fun x : Mat F n => x * x = 1).card : ℚ) := by exact_mod_cast hadd
  linarith [hJ_eq]

lemma k2_N2_card (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    ((univ.filter fun p : Mat F n × Mat F n => hits (![p.1, p.2] : Fin 2 → Mat F n) = 2).card : ℚ) =
      2 * (Fintype.card (Mat F n) : ℚ) + (J F n : ℚ) - 3 := by
  classical
  let A := Mat F n
  let S2a : Finset (A × A) := univ.filter fun p => p.1 = 1 ∧ p.2 ≠ 1
  let S2b : Finset (A × A) := univ.filter fun p => p.2 = 1 ∧ p.1 ≠ 1
  let S2c : Finset (A × A) := univ.filter fun p => p.1 = p.2 ∧ p.1 * p.2 = 1 ∧ p.1 ≠ 1
  have hN2_set : univ.filter (fun p : A × A => hits (![p.1, p.2] : Fin 2 → A) = 2) =
      S2a ∪ (S2b ∪ S2c) := by
    ext ⟨x, y⟩; simp [S2a, S2b, S2c, hits_fin2_eq_two_iff]
  have hS2a : (S2a.card : ℚ) = (Fintype.card A : ℚ) - 1 := by
    have heq : S2a.card = (univ.filter fun y : A => y ≠ 1).card :=
      Finset.card_bij (fun p _ => p.2) (fun p hp => by simp [S2a] at hp ⊢; exact hp.2)
        (fun p₁ hp₁ p₂ hp₂ h => Prod.ext (by simp [S2a] at hp₁ hp₂; rw [hp₁.1, hp₂.1]) h)
        (fun y hy => ⟨(1, y), by simp [S2a] at hy ⊢; exact hy, rfl⟩)
    rw [heq, card_ne_one_rat]
  have hS2b : (S2b.card : ℚ) = (Fintype.card A : ℚ) - 1 := by
    have heq : S2b.card = (univ.filter fun x : A => x ≠ 1).card :=
      Finset.card_bij (fun p _ => p.1) (fun p hp => by simp [S2b] at hp ⊢; exact hp.2)
        (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h (by simp [S2b] at hp₁ hp₂; rw [hp₁.1, hp₂.1]))
        (fun x hx => ⟨(x, 1), by simp [S2b] at hx ⊢; exact hx, rfl⟩)
    rw [heq, card_ne_one_rat]
  have hS2c : (S2c.card : ℚ) = (J F n : ℚ) - 1 := by
    have heq : S2c.card = (univ.filter fun x : A => x * x = 1 ∧ x ≠ 1).card :=
      Finset.card_bij (fun p _ => p.1)
        (fun p hp => by simp [S2c] at hp ⊢; rcases hp with ⟨h1, h2, h3⟩; rw [← h1] at h2; exact ⟨h2, h3⟩)
        (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h (by simp [S2c] at hp₁ hp₂; rw [← hp₁.1, ← hp₂.1, h]))
        (fun x hx => ⟨(x, x), by simp [S2c] at hx ⊢; exact hx, rfl⟩)
    rw [heq, card_J_ne1_rat]
  rw [hN2_set, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · push_cast; linarith [hS2a, hS2b, hS2c]
  · rw [Finset.disjoint_left]; intro p hp1 hp2; simp [S2b, S2c] at hp1 hp2; exact hp2.2.2 (hp2.1.trans hp1.1)
  · rw [Finset.disjoint_left]; intro p hp1 hp2
    simp [S2a, S2b, S2c] at hp1 hp2
    rcases hp2 with h | h
    · exact h.2 hp1.1
    · exact h.2.2 hp1.1

lemma k2_B4_card (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    ((univ.filter fun p : Mat F n × Mat F n =>
      p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 ≠ p.2 ∧ p.1 * p.2 = 1).card : ℚ) = (G F n : ℚ) - (J F n : ℚ) := by
  classical
  let A := Mat F n
  have hG_eq : (G F n : ℚ) = ((univ.filter fun p : A × A => p.1 * p.2 = 1).card : ℚ) := by
    unfold G; rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]; congr 1
    let e : Aˣ ≃ {p : A × A // p.1 * p.2 = 1} :=
      { toFun := fun u => ⟨(u.1, u.2), u.3⟩
        invFun := fun p => ⟨p.1.1, p.1.2, p.2, mat_mul_eq_one_comm p.2⟩
        left_inv := fun u => by ext; rfl
        right_inv := fun p => by ext <;> rfl }
    exact Fintype.card_congr e
  have hJ_eq : (J F n : ℚ) = ((univ.filter fun x : A => x * x = 1).card : ℚ) := by
    unfold J; rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  let B4 : Finset (A × A) := univ.filter fun p => p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 ≠ p.2 ∧ p.1 * p.2 = 1
  let B4c : Finset (A × A) := univ.filter fun p => p.1 * p.2 = 1 ∧ p.1 = p.2
  have hdisj : Disjoint B4 B4c := by
    rw [Finset.disjoint_left]; intro p hp1 hp2; simp [B4, B4c] at hp1 hp2; exact hp1.2.2.1 hp2.2
  have hunion : B4 ∪ B4c = univ.filter fun p : A × A => p.1 * p.2 = 1 := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B4, B4c]
    constructor
    · rintro (h | h); exact h.2.2.2; exact h.1
    · intro hxy
      by_cases hxeq : x = y
      · exact Or.inr ⟨hxy, hxeq⟩
      · refine Or.inl ⟨?_, ?_, hxeq, hxy⟩
        · intro hx1; subst hx1; rw [one_mul] at hxy; exact hxeq hxy.symm
        · intro hy1; subst hy1; rw [mul_one] at hxy; exact hxeq hxy
  have hB4c : (B4c.card : ℚ) = (J F n : ℚ) := by
    have heq : B4c.card = (univ.filter fun x : A => x * x = 1).card :=
      Finset.card_bij (fun p _ => p.1)
        (fun p hp => by simp [B4c] at hp ⊢; rw [← hp.2] at hp; exact hp.1)
        (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h (by simp [B4c] at hp₁ hp₂; rw [← hp₁.2, ← hp₂.2, h]))
        (fun x hx => ⟨(x, x), by simp [B4c] at hx ⊢; exact hx, rfl⟩)
    rw [heq, ← hJ_eq]
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hsum
  have hq : ((univ.filter fun p : A × A => p.1 * p.2 = 1).card : ℚ) = (B4.card : ℚ) + (B4c.card : ℚ) := by
    exact_mod_cast hsum
  linarith [hG_eq, hB4c]

lemma k2_B5_card (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    ((univ.filter fun p : Mat F n × Mat F n =>
      p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 ≠ p.2 ∧ p.1 * p.2 ≠ 1 ∧ p.1 * p.2 = p.1).card : ℚ) =
      (T F n : ℚ) - (Fintype.card (Mat F n) : ℚ) - (D F n : ℚ) + 1 := by
  classical
  let A := Mat F n
  have hT_eq : (T F n : ℚ) = ((univ.filter fun p : A × A => p.1 * p.2 = p.1).card : ℚ) := by
    unfold T; rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]; congr 1
    let e : ZeroPairs A ≃ {p : A × A // p.1 * p.2 = p.1} :=
      { toFun := fun p => ⟨(p.1.1, p.1.2 + 1), by rw [mul_add, p.2, zero_add, mul_one]⟩
        invFun := fun p => ⟨(p.1.1, p.1.2 - 1), by rw [mul_sub, p.2, mul_one, sub_self]⟩
        left_inv := fun p => by ext <;> simp
        right_inv := fun p => by ext <;> simp }
    exact Fintype.card_congr e
  let B5 : Finset (A × A) := univ.filter fun p => p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 ≠ p.2 ∧ p.1 * p.2 ≠ 1 ∧ p.1 * p.2 = p.1
  let B5a : Finset (A × A) := univ.filter fun p => p.2 = 1
  let B5b : Finset (A × A) := univ.filter fun p => p.1 = p.2 ∧ p.1 * p.1 = p.1 ∧ p.1 ≠ 1
  have hdisj1 : Disjoint B5a B5b := by
    rw [Finset.disjoint_left]; intro p hp1 hp2; simp [B5a, B5b] at hp1 hp2; exact hp2.2.2 (hp2.1.trans hp1)
  have hdisj2 : Disjoint B5 (B5a ∪ B5b) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp [B5, B5a, B5b] at hp1 hp2
    rcases hp2 with h | h
    · exact hp1.2.1 h
    · exact hp1.2.2.1 h.1
  have hunion : B5 ∪ (B5a ∪ B5b) = univ.filter fun p : A × A => p.1 * p.2 = p.1 := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B5, B5a, B5b]
    constructor
    · rintro (h | h | h); exact h.2.2.2.2; rw [h, mul_one]; rw [← h.1]; exact h.2.1
    · intro hxy
      by_cases hy1 : y = 1
      · exact Or.inr (Or.inl hy1)
      · by_cases hxeq : x = y
        · refine Or.inr (Or.inr ⟨hxeq, ?_, ?_⟩)
          · rwa [← hxeq] at hxy
          · rwa [hxeq]
        · refine Or.inl ⟨?_, hy1, hxeq, ?_, hxy⟩
          · intro hx1; subst hx1; rw [one_mul] at hxy; exact hy1 hxy
          · intro h1; rw [h1] at hxy; exact hy1 (by rw [← hxy] at h1; simpa using h1)
  have hB5a : (B5a.card : ℚ) = (Fintype.card A : ℚ) := by
    have heq : B5a.card = Fintype.card A := by
      rw [← Finset.card_univ]
      exact Finset.card_bij (fun p _ => p.1) (fun _ _ => mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h (by simp [B5a] at hp₁ hp₂; rw [hp₁, hp₂]))
        (fun x _ => ⟨(x, 1), by simp [B5a], rfl⟩)
    exact_mod_cast heq
  have hB5b : (B5b.card : ℚ) = (D F n : ℚ) - 1 := by
    have heq : B5b.card = (univ.filter fun x : A => x * x = x ∧ x ≠ 1).card :=
      Finset.card_bij (fun p _ => p.1)
        (fun p hp => by simp [B5b] at hp ⊢; exact ⟨hp.2.1, hp.2.2⟩)
        (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h (by simp [B5b] at hp₁ hp₂; rw [← hp₁.1, ← hp₂.1, h]))
        (fun x hx => ⟨(x, x), by simp [B5b] at hx ⊢; exact hx, rfl⟩)
    rw [heq, card_D_ne1_rat]
  have hsum : (univ.filter fun p : A × A => p.1 * p.2 = p.1).card = B5.card + (B5a.card + B5b.card) := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  have hq : ((univ.filter fun p : A × A => p.1 * p.2 = p.1).card : ℚ) =
      (B5.card : ℚ) + ((B5a.card : ℚ) + (B5b.card : ℚ)) := by exact_mod_cast hsum
  linarith [hT_eq, hB5a, hB5b]

lemma k2_B6_card (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    ((univ.filter fun p : Mat F n × Mat F n =>
      p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 ≠ p.2 ∧ p.1 * p.2 ≠ 1 ∧ p.1 * p.2 ≠ p.1 ∧ p.1 * p.2 = p.2).card : ℚ) =
      (T F n : ℚ) - (Fintype.card (Mat F n) : ℚ) - (D F n : ℚ) + 1 := by
  classical
  let A := Mat F n
  have hT_eq : (T F n : ℚ) = ((univ.filter fun p : A × A => p.1 * p.2 = p.2).card : ℚ) := by
    unfold T; rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]; congr 1
    let e : ZeroPairs A ≃ {p : A × A // p.1 * p.2 = p.2} :=
      { toFun := fun p => ⟨(p.1.1 + 1, p.1.2), by rw [add_mul, p.2, zero_add, one_mul]⟩
        invFun := fun p => ⟨(p.1.1 - 1, p.1.2), by rw [sub_mul, p.2, one_mul, sub_self]⟩
        left_inv := fun p => by ext <;> simp
        right_inv := fun p => by ext <;> simp }
    exact Fintype.card_congr e
  let B6 : Finset (A × A) := univ.filter fun p => p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 ≠ p.2 ∧ p.1 * p.2 ≠ 1 ∧ p.1 * p.2 ≠ p.1 ∧ p.1 * p.2 = p.2
  let B6a : Finset (A × A) := univ.filter fun p => p.1 = 1
  let B6b : Finset (A × A) := univ.filter fun p => p.1 = p.2 ∧ p.1 * p.1 = p.1 ∧ p.1 ≠ 1
  have hdisj1 : Disjoint B6a B6b := by
    rw [Finset.disjoint_left]; intro p hp1 hp2; simp [B6a, B6b] at hp1 hp2; exact hp2.2.2 hp1
  have hdisj2 : Disjoint B6 (B6a ∪ B6b) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp [B6, B6a, B6b] at hp1 hp2
    rcases hp2 with h | h
    · exact hp1.1 h
    · exact hp1.2.2.1 h.1
  have hunion : B6 ∪ (B6a ∪ B6b) = univ.filter fun p : A × A => p.1 * p.2 = p.2 := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B6, B6a, B6b]
    constructor
    · rintro (h | h | h); exact h.2.2.2.2.2; rw [h, one_mul]; rw [← h.1]; exact h.2.1
    · intro hxy
      by_cases hx1 : x = 1
      · exact Or.inr (Or.inl hx1)
      · by_cases hxeq : x = y
        · refine Or.inr (Or.inr ⟨hxeq, ?_, hx1⟩)
          rwa [← hxeq] at hxy
        · refine Or.inl ⟨hx1, ?_, hxeq, ?_, ?_, hxy⟩
          · intro hy1; subst hy1; rw [mul_one] at hxy; exact hx1 hxy
          · intro h1; rw [h1] at hxy; exact hx1 (by rw [← hxy] at h1; simpa using h1)
          · intro h2; exact hxeq (h2.symm.trans hxy)
  have hB6a : (B6a.card : ℚ) = (Fintype.card A : ℚ) := by
    have heq : B6a.card = Fintype.card A := by
      rw [← Finset.card_univ]
      exact Finset.card_bij (fun p _ => p.2) (fun _ _ => mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h => Prod.ext (by simp [B6a] at hp₁ hp₂; rw [hp₁, hp₂]) h)
        (fun y _ => ⟨(1, y), by simp [B6a], rfl⟩)
    exact_mod_cast heq
  have hB6b : (B6b.card : ℚ) = (D F n : ℚ) - 1 := by
    have heq : B6b.card = (univ.filter fun x : A => x * x = x ∧ x ≠ 1).card :=
      Finset.card_bij (fun p _ => p.1)
        (fun p hp => by simp [B6b] at hp ⊢; exact ⟨hp.2.1, hp.2.2⟩)
        (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h (by simp [B6b] at hp₁ hp₂; rw [← hp₁.1, ← hp₂.1, h]))
        (fun x hx => ⟨(x, x), by simp [B6b] at hx ⊢; exact hx, rfl⟩)
    rw [heq, card_D_ne1_rat]
  have hsum : (univ.filter fun p : A × A => p.1 * p.2 = p.2).card = B6.card + (B6a.card + B6b.card) := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  have hq : ((univ.filter fun p : A × A => p.1 * p.2 = p.2).card : ℚ) =
      (B6.card : ℚ) + ((B6a.card : ℚ) + (B6b.card : ℚ)) := by exact_mod_cast hsum
  linarith [hT_eq, hB6a, hB6b]

lemma k2_N1_card (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    ((univ.filter fun p : Mat F n × Mat F n => 1 ≤ hits (![p.1, p.2] : Fin 2 → Mat F n)).card : ℚ) =
      (Fintype.card (Mat F n) : ℚ) + (G F n : ℚ) + 2 * (T F n : ℚ) - 2 * (D F n : ℚ) - (J F n : ℚ) := by
  classical
  let A := Mat F n
  let B1 : Finset (A × A) := univ.filter fun p => p.1 = 1
  let B2 : Finset (A × A) := univ.filter fun p => p.1 ≠ 1 ∧ p.2 = 1
  let B3 : Finset (A × A) := univ.filter fun p => p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 = p.2
  let B4 : Finset (A × A) := univ.filter fun p => p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 ≠ p.2 ∧ p.1 * p.2 = 1
  let B5 : Finset (A × A) := univ.filter fun p => p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 ≠ p.2 ∧ p.1 * p.2 ≠ 1 ∧ p.1 * p.2 = p.1
  let B6 : Finset (A × A) := univ.filter fun p => p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 ≠ p.2 ∧ p.1 * p.2 ≠ 1 ∧ p.1 * p.2 ≠ p.1 ∧ p.1 * p.2 = p.2
  have hB1 : (B1.card : ℚ) = (Fintype.card A : ℚ) := by
    have heq : B1.card = Fintype.card A := by
      rw [← Finset.card_univ]
      exact Finset.card_bij (fun p _ => p.2) (fun _ _ => mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h => Prod.ext (by simp [B1] at hp₁ hp₂; rw [hp₁, hp₂]) h)
        (fun y _ => ⟨(1, y), by simp [B1], rfl⟩)
    exact_mod_cast heq
  have hB2 : (B2.card : ℚ) = (Fintype.card A : ℚ) - 1 := by
    have heq : B2.card = (univ.filter fun x : A => x ≠ 1).card :=
      Finset.card_bij (fun p _ => p.1) (fun p hp => by simp [B2] at hp ⊢; exact hp.1)
        (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h (by simp [B2] at hp₁ hp₂; rw [hp₁.2, hp₂.2]))
        (fun x hx => ⟨(x, 1), by simp [B2] at hx ⊢; exact hx, rfl⟩)
    rw [heq, card_ne_one_rat]
  have hB3 : (B3.card : ℚ) = (Fintype.card A : ℚ) - 1 := by
    have heq : B3.card = (univ.filter fun x : A => x ≠ 1).card :=
      Finset.card_bij (fun p _ => p.1) (fun p hp => by simp [B3] at hp ⊢; exact hp.1)
        (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h (by simp [B3] at hp₁ hp₂; rw [← hp₁.2.2, ← hp₂.2.2, h]))
        (fun x hx => ⟨(x, x), by simp [B3] at hx ⊢; exact hx, rfl⟩)
    rw [heq, card_ne_one_rat]
  have hB4 : (B4.card : ℚ) = (G F n : ℚ) - (J F n : ℚ) := k2_B4_card F n
  have hB5 : (B5.card : ℚ) = (T F n : ℚ) - (Fintype.card A : ℚ) - (D F n : ℚ) + 1 := k2_B5_card F n
  have hB6 : (B6.card : ℚ) = (T F n : ℚ) - (Fintype.card A : ℚ) - (D F n : ℚ) + 1 := k2_B6_card F n
  have hunion : univ.filter (fun p : A × A => 1 ≤ hits (![p.1, p.2] : Fin 2 → A)) =
      B1 ∪ (B2 ∪ (B3 ∪ (B4 ∪ (B5 ∪ B6)))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      B1, B2, B3, B4, B5, B6, hits_fin2_ge_one_iff]
    tauto
  rw [hunion]
  repeat rw [Finset.card_union_of_disjoint]
  · push_cast; linarith [hB1, hB2, hB3, hB4, hB5, hB6]
  · rw [Finset.disjoint_left]; intro p h1 h2; simp [B5, B6] at h1 h2; exact h2.2.2.2.2.1 h1.2.2.2.2
  · rw [Finset.disjoint_left]; intro p h1 h2; simp [B4, B5, B6] at h1 h2; tauto
  · rw [Finset.disjoint_left]; intro p h1 h2; simp [B3, B4, B5, B6] at h1 h2; tauto
  · rw [Finset.disjoint_left]; intro p h1 h2; simp [B2, B3, B4, B5, B6] at h1 h2; tauto
  · rw [Finset.disjoint_left]; intro p h1 h2; simp [B1, B2, B3, B4, B5, B6] at h1 h2; tauto

lemma k2_mean_and_variance (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    let A := Mat F n
    let M : ℚ := (Fintype.card F) ^ (n * n)
    let μ := (3 * M + G F n + 2 * T F n - 2 * D F n - 3) / M ^ 2
    (∑ a : Fin 2 → A, (hits a : ℚ)) / M ^ 2 = μ ∧
    (∑ a : Fin 2 → A, ((hits a : ℚ) - μ) ^ 2) / M ^ 2 =
      (7 * M + G F n + 2 * J F n + 2 * T F n - 2 * D F n - 9) / M ^ 2 - μ ^ 2 := by
  classical
  let A := Mat F n
  have hcardA : (Fintype.card A : ℚ) = (Fintype.card F : ℚ) ^ (n * n) := by
    exact_mod_cast card_mat_eq (F := F) n
  have hM_pos : (0 : ℚ) < (Fintype.card A : ℚ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hN1_card := k2_N1_card F n
  have hN2_card := k2_N2_card F n
  have hsum_hits : (∑ a : Fin 2 → A, (hits a : ℚ)) =
      3 * (Fintype.card A : ℚ) + (G F n : ℚ) + 2 * (T F n : ℚ) - 2 * (D F n : ℚ) - 3 := by
    rw [Fintype.sum_equiv (fin2Equiv A) _ (fun p : A × A => (hits (![p.1, p.2] : Fin 2 → A) : ℚ))
      (fun a => by
        have ha : ![a 0, a 1] = a := (fin2Equiv A).left_inv a
        change (hits a : ℚ) = (hits (![a 0, a 1] : Fin 2 → A) : ℚ)
        rw [ha])]
    have hpt : ∀ p : A × A, (hits (![p.1, p.2] : Fin 2 → A) : ℚ) =
        (if 1 ≤ hits (![p.1, p.2] : Fin 2 → A) then 1 else 0) +
        (if hits (![p.1, p.2] : Fin 2 → A) = 2 then 1 else 0) := by
      intro p
      have hle := hits_fin2_le_two p.1 p.2
      interval_cases hits (![p.1, p.2] : Fin 2 → A) <;> norm_num
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_boole]
    linarith [hN1_card, hN2_card]
  have hsum_sq : (∑ a : Fin 2 → A, ((hits a : ℚ)) ^ 2) =
      7 * (Fintype.card A : ℚ) + (G F n : ℚ) + 2 * (J F n : ℚ) + 2 * (T F n : ℚ) - 2 * (D F n : ℚ) - 9 := by
    rw [Fintype.sum_equiv (fin2Equiv A) _ (fun p : A × A => ((hits (![p.1, p.2] : Fin 2 → A) : ℚ)) ^ 2)
      (fun a => by
        have ha : ![a 0, a 1] = a := (fin2Equiv A).left_inv a
        change ((hits a : ℚ)) ^ 2 = ((hits (![a 0, a 1] : Fin 2 → A) : ℚ)) ^ 2
        rw [ha])]
    have hpt : ∀ p : A × A, ((hits (![p.1, p.2] : Fin 2 → A) : ℚ)) ^ 2 =
        (if 1 ≤ hits (![p.1, p.2] : Fin 2 → A) then 1 else 0) +
        3 * (if hits (![p.1, p.2] : Fin 2 → A) = 2 then 1 else 0) := by
      intro p
      have hle := hits_fin2_le_two p.1 p.2
      interval_cases hits (![p.1, p.2] : Fin 2 → A) <;> norm_num
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
    linarith [hN1_card, hN2_card]
  dsimp only
  rw [← hcardA]
  set M : ℚ := (Fintype.card A : ℚ)
  set μ : ℚ := (3 * M + (G F n : ℚ) + 2 * (T F n : ℚ) - 2 * (D F n : ℚ) - 3) / M ^ 2
  have hmean : (∑ a : Fin 2 → A, (hits a : ℚ)) / M ^ 2 = μ := by
    rw [hsum_hits]
  refine ⟨hmean, ?_⟩
  have hexpand : ∑ a : Fin 2 → A, ((hits a : ℚ) - μ) ^ 2 =
      (∑ a : Fin 2 → A, (hits a : ℚ) ^ 2) - 2 * μ * (∑ a : Fin 2 → A, (hits a : ℚ)) +
        (Fintype.card (Fin 2 → A) : ℚ) * μ ^ 2 := by
    have hpt : ∀ a : Fin 2 → A, ((hits a : ℚ) - μ) ^ 2 =
        (hits a : ℚ) ^ 2 - 2 * μ * (hits a : ℚ) + μ ^ 2 := fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard2 : (Fintype.card (Fin 2 → A) : ℚ) = M ^ 2 := by
    simp [M, Fintype.card_fun]
  rw [hexpand, hcard2, hsum_sq]
  have hsum_eq_M2μ : (∑ a : Fin 2 → A, (hits a : ℚ)) = M ^ 2 * μ := by
    rw [← hmean, mul_div_cancel₀ _ (pow_pos hM_pos 2).ne']
  rw [hsum_eq_M2μ]
  field_simp [hM_pos.ne']
  ring

-- ============================================================
-- Part 4: rankRec for ZeroPairs T and |GL_n(F)| = G
-- ============================================================

lemma finrank_sup_span_singleton_of_notMem {F : Type*} [Field F] {n : ℕ}
    (W : Submodule F (Fin n → F)) {v : Fin n → F} (hv : v ∉ W) :
    Module.finrank F ↥(W ⊔ Submodule.span F {v}) = Module.finrank F W + 1 := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ W.zero_mem)
  have hinf : W ⊓ Submodule.span F {v} = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxW, hxS⟩
    have hxS' : x ∈ Submodule.span F {v} := SetLike.mem_coe.mp hxS
    rw [Submodule.mem_span_singleton] at hxS'
    rcases hxS' with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      apply hv
      have := W.smul_mem c⁻¹ (SetLike.mem_coe.mp hxW)
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have hspan : Module.finrank F ↥(Submodule.span F {v}) = 1 :=
    finrank_span_singleton hv0
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span F {v})
  rw [hinf, finrank_bot, add_zero, hspan] at hmod
  exact hmod

lemma sum_rank_eq_rankRec (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    (w : ℕ → ℕ) :
    ∀ (t : ℕ) (W : Submodule F (Fin n → F)),
      (∑ v : Fin t → (Fin n → F),
        w (Module.finrank F ↥(W ⊔ Submodule.span F (Set.range v)))) =
      rankRec (Fintype.card F) n w t (Module.finrank F W)
  | 0, W => by
    have h1 : (Finset.univ : Finset (Fin 0 → (Fin n → F))) = {Fin.elim0} := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim v Fin.elim0
    rw [h1, Finset.sum_singleton]
    have hr : Set.range (Fin.elim0 : Fin 0 → (Fin n → F)) = ∅ := Set.range_eq_empty _
    rw [hr, Submodule.span_empty, sup_bot_eq]
    rfl
  | t + 1, W => by
    classical
    let e : (Fin (t + 1) → (Fin n → F)) ≃ (Fin n → F) × (Fin t → (Fin n → F)) :=
      { toFun := fun v => (v 0, Fin.tail v)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun v => Fin.cons_self_tail v
        right_inv := fun p => Prod.ext (by simp) (by ext i; simp [Fin.tail]) }
    rw [Fintype.sum_equiv e _
      (fun p => w (Module.finrank F ↥(W ⊔ Submodule.span F (Set.range (Fin.cons p.1 p.2)))))
      (fun v => by
        have h : Fin.cons (e v).1 (e v).2 = v := Fin.cons_self_tail v
        rw [h])]
    rw [Fintype.sum_prod_type]
    have hsup : ∀ (v0 : Fin n → F) (v' : Fin t → (Fin n → F)),
        W ⊔ Submodule.span F (Set.range (Fin.cons v0 v')) =
          (W ⊔ Submodule.span F {v0}) ⊔ Submodule.span F (Set.range v') := by
      intro v0 v'
      rw [Fin.range_cons, Submodule.span_insert, sup_assoc]
    have hfr : ∀ (v0 : Fin n → F) (v' : Fin t → (Fin n → F)),
        w (Module.finrank F ↥(W ⊔ Submodule.span F (Set.range (Fin.cons v0 v')))) =
          w (Module.finrank F ↥((W ⊔ Submodule.span F {v0}) ⊔ Submodule.span F (Set.range v'))) := by
      intro v0 v'
      rw [hsup v0 v']
    simp_rw [hfr, sum_rank_eq_rankRec F n w t]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v0 : Fin n → F => v0 ∈ W)]
    have hin : ∀ v0 ∈ univ.filter (fun v0 : Fin n → F => v0 ∈ W),
        rankRec (Fintype.card F) n w t (Module.finrank F ↥(W ⊔ Submodule.span F {v0})) =
          rankRec (Fintype.card F) n w t (Module.finrank F W) := by
      intro v0 hv0
      have hmem : v0 ∈ W := (Finset.mem_filter.mp hv0).2
      have hW : W ⊔ Submodule.span F {v0} = W :=
        sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
      rw [hW]
    have hout : ∀ v0 ∈ univ.filter (fun v0 : Fin n → F => v0 ∉ W),
        rankRec (Fintype.card F) n w t (Module.finrank F ↥(W ⊔ Submodule.span F {v0})) =
          rankRec (Fintype.card F) n w t (Module.finrank F W + 1) := by
      intro v0 hv0
      rw [finrank_sup_span_singleton_of_notMem W (Finset.mem_filter.mp hv0).2]
    rw [Finset.sum_congr rfl hin, Finset.sum_congr rfl hout,
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hcardW : (univ.filter (fun v0 : Fin n → F => v0 ∈ W)).card =
        Fintype.card F ^ Module.finrank F W := by
      rw [← Fintype.card_subtype]
      exact Module.card_eq_pow_finrank (K := F) (V := W)
    have hcardV : Fintype.card (Fin n → F) = Fintype.card F ^ n := by
      simp [Fintype.card_fun, Fintype.card_fin]
    have hcard_notW : (univ.filter (fun v0 : Fin n → F => v0 ∉ W)).card =
        Fintype.card F ^ n - Fintype.card F ^ Module.finrank F W := by
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun v0 : Fin n → F => v0 ∈ W)
      rw [Finset.card_univ, hcardV, hcardW] at htot
      omega
    rw [hcardW, hcard_notW]
    rfl

lemma T_eq_rankRec (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    T F n = rankRec (Fintype.card F) n (fun r => Fintype.card F ^ (n * (n - r))) n 0 := by
  classical
  have hrec := sum_rank_eq_rankRec F n (fun r => Fintype.card F ^ (n * (n - r))) n (⊥ : Submodule F (Fin n → F))
  rw [finrank_bot] at hrec
  rw [← hrec]
  unfold T
  rw [Nat.card_eq_fintype_card]
  -- Identify ZeroPairs with sigma over A of {B | A * B = 0}
  let e1 : ZeroPairs (Mat F n) ≃ Σ A : Mat F n, {B : Mat F n // A * B = 0} :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e1, Fintype.card_sigma]
  -- Reindex A : Mat F n via transpose to v : Fin n → (Fin n → F)
  let eT : Mat F n ≃ (Fin n → (Fin n → F)) :=
    { toFun := fun A j i => A i j
      invFun := fun v i j => v j i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv eT _ (fun v => Fintype.card F ^ (n * (n - Module.finrank F ↥(⊥ ⊔ Submodule.span F (Set.range v)))))]
  intro A
  rw [bot_sup_eq]
  have hrange : LinearMap.range A.mulVecLin = Submodule.span F (Set.range (eT A)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hlin : A.mulVecLin x = ∑ j : Fin n, x j • eT A j := by
        ext i
        rw [Finset.sum_apply]
        change ∑ j : Fin n, A i j * x j = ∑ j : Fin n, x j * A i j
        refine Finset.sum_congr rfl fun j _ => mul_comm (A i j) (x j)
      rw [hlin]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      change ∑ k : Fin n, A i k * (Pi.single j (1 : F) : Fin n → F) k = eT A j i
      rw [Finset.sum_eq_single j]
      · simp; rfl
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (mem_univ j) h
  have hker_dim : Module.finrank F (LinearMap.ker A.mulVecLin) =
      n - Module.finrank F ↥(Submodule.span F (Set.range (eT A))) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [hrange, Module.finrank_fin_fun] at hrn
    omega
  let eB : {B : Mat F n // A * B = 0} ≃ (Fin n → LinearMap.ker A.mulVecLin) :=
    { toFun := fun B j => ⟨fun i => B.1 i j, by
        rw [LinearMap.mem_ker]
        ext i
        have hij := congrFun (congrFun B.2 i) j
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct] using hij⟩
      invFun := fun f => ⟨Matrix.of fun i j => (f j).1 i, by
        ext i j
        have hj : ∑ k : Fin n, A i k * (f j).1 k = 0 := congrFun (LinearMap.mem_ker.mp (f j).2) i
        exact hj⟩
      left_inv := fun B => by ext i j; rfl
      right_inv := fun f => by ext j i; rfl }
  rw [Fintype.card_congr eB, Fintype.card_fun, Fintype.card_fin,
      Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker A.mulVecLin),
      hker_dim, ← pow_mul, mul_comm]

lemma rankRec_indicator_eq_zero (q n : ℕ) :
    ∀ t r, r + t < n → rankRec q n (fun k => if k = n then 1 else 0) t r = 0
  | 0, r, h => by simp [rankRec]; omega
  | t + 1, r, h => by
    simp only [rankRec]
    rw [rankRec_indicator_eq_zero q n t r (by omega),
        rankRec_indicator_eq_zero q n t (r + 1) (by omega)]
    simp

lemma rankRec_indicator_eq_prod (q n : ℕ) :
    ∀ t r, r + t = n →
      rankRec q n (fun k => if k = n then 1 else 0) t r =
        ∏ j : Fin t, (q ^ n - q ^ (r + j.val))
  | 0, r, h => by
    have hr : r = n := by omega
    simp [rankRec, hr]
  | t + 1, r, h => by
    simp only [rankRec]
    rw [rankRec_indicator_eq_zero q n t r (by omega), mul_zero, zero_add,
        rankRec_indicator_eq_prod q n t (r + 1) (by omega), Fin.prod_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 2; omega

lemma G_eq_prod (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    G F n = ∏ j : Fin n, (Fintype.card F ^ n - Fintype.card F ^ j.val) := by
  classical
  have hrec := sum_rank_eq_rankRec F n (fun r => if r = n then 1 else 0) n (⊥ : Submodule F (Fin n → F))
  rw [finrank_bot, rankRec_indicator_eq_prod _ n n 0 (zero_add n)] at hrec
  simp only [zero_add] at hrec
  rw [← hrec]
  unfold G
  rw [Nat.card_eq_fintype_card]
  let eT : Mat F n ≃ (Fin n → (Fin n → F)) :=
    { toFun := fun A j i => A i j
      invFun := fun v i j => v j i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hisUnit_iff : ∀ A : Mat F n,
      IsUnit A ↔ Module.finrank F ↥(⊥ ⊔ Submodule.span F (Set.range (eT A))) = n := by
    intro A
    rw [bot_sup_eq]
    have hrange : LinearMap.range A.mulVecLin = Submodule.span F (Set.range (eT A)) := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        have hlin : A.mulVecLin x = ∑ j : Fin n, x j • eT A j := by
          ext i
          rw [Finset.sum_apply]
          change ∑ j : Fin n, A i j * x j = ∑ j : Fin n, x j * A i j
          refine Finset.sum_congr rfl fun j _ => mul_comm (A i j) (x j)
        rw [hlin]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        refine ⟨Pi.single j 1, ?_⟩
        ext i
        change ∑ k : Fin n, A i k * (Pi.single j (1 : F) : Fin n → F) k = eT A j i
        rw [Finset.sum_eq_single j]
        · simp; rfl
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h; exact absurd (mem_univ j) h
    rw [← hrange]
    constructor
    · rintro ⟨u, rfl⟩
      have htop : LinearMap.range (u : Mat F n).mulVecLin = ⊤ := by
        rw [eq_top_iff]
        intro y _
        refine ⟨(u⁻¹ : Mat F n).mulVecLin y, ?_⟩
        simp [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      rw [htop, finrank_top, Module.finrank_fin_fun]
    · intro hdim
      have htop : LinearMap.range A.mulVecLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hdim, Module.finrank_fin_fun])
      have hsurj : Function.Surjective A.mulVecLin := LinearMap.range_eq_top.mp htop
      have hbij : Function.Bijective A.mulVecLin :=
        ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
      let eL : (Fin n → F) ≃ₗ[F] (Fin n → F) := LinearEquiv.ofBijective A.mulVecLin hbij
      let B : Mat F n := LinearMap.toMatrix' eL.symm.toLinearMap
      have hAB : A * B = 1 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one]
        change A.mulVecLin.comp (LinearMap.toMatrix'.symm B) = LinearMap.id
        rw [LinearEquiv.symm_apply_apply]
        exact LinearMap.ext fun x => eL.apply_symm_apply x
      exact ⟨⟨A, B, hAB, mat_mul_eq_one_comm hAB⟩, rfl⟩
  let eU : (Mat F n)ˣ ≃ {A : Mat F n // IsUnit A} :=
    { toFun := fun u => ⟨u.1, ⟨u, rfl⟩⟩
      invFun := fun A => A.2.unit
      left_inv := fun u => by ext; simp
      right_inv := fun A => by ext; simp }
  rw [Fintype.card_congr eU, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fintype.sum_equiv eT _
    (fun v => if Module.finrank F ↥(⊥ ⊔ Submodule.span F (Set.range v)) = n then 1 else 0)]
  intro A
  simp [hisUnit_iff A]

-- ============================================================
-- Part 5: Uniform group pairMatches over Aˣ
-- ============================================================

lemma wordProduct_update_false {G : Type*} [Monoid G] :
    ∀ {k : ℕ} (a : Fin k → G) (w : Fin k → Bool) (i₀ : Fin k),
      w i₀ = false → ∀ x : G, wordProduct (Function.update a i₀ x) w = wordProduct a w
  | 0, _, _, i₀, _, _ => Fin.elim0 i₀
  | k + 1, a, w, i₀, hw, x => by
    refine Fin.lastCases (fun hw' => ?_) (fun j hw' => ?_) i₀ hw
    · have hinit : Fin.init (Function.update a (Fin.last k) x) = Fin.init a := by
        ext m; simp [Fin.init, Function.update_of_ne (Fin.castSucc_lt_last m).ne]
      change (if w (Fin.last k) then _ else wordProduct (Fin.init (Function.update a (Fin.last k) x)) (Fin.init w)) =
        if w (Fin.last k) then _ else wordProduct (Fin.init a) (Fin.init w)
      simp only [hw', Bool.false_eq_true, ↓reduceIte, hinit]
    · have hlast : Function.update a j.castSucc x (Fin.last k) = a (Fin.last k) :=
        Function.update_of_ne (Fin.castSucc_lt_last j).ne.symm x a
      have hinit : Fin.init (Function.update a j.castSucc x) = Function.update (Fin.init a) j x := by
        ext m
        by_cases hm : m = j
        · subst hm; simp [Fin.init]
        · simp [Fin.init, Function.update_of_ne hm,
                Function.update_of_ne (fun h => hm (Fin.castSucc_inj.mp h))]
      change (if w (Fin.last k) then wordProduct (Fin.init (Function.update a j.castSucc x)) (Fin.init w) * Function.update a j.castSucc x (Fin.last k)
          else wordProduct (Fin.init (Function.update a j.castSucc x)) (Fin.init w)) =
        (if w (Fin.last k) then wordProduct (Fin.init a) (Fin.init w) * a (Fin.last k)
          else wordProduct (Fin.init a) (Fin.init w))
      rw [hinit, hlast, wordProduct_update_false (Fin.init a) (Fin.init w) j hw' x]

lemma wordProduct_update_true {G : Type*} [Monoid G] :
    ∀ {k : ℕ} (a : Fin k → G) (w : Fin k → Bool) (i₀ : Fin k),
      w i₀ = true → ∃ L R : G, ∀ x : G, wordProduct (Function.update a i₀ x) w = L * x * R
  | 0, _, _, i₀, _ => Fin.elim0 i₀
  | k + 1, a, w, i₀, hw => by
    refine Fin.lastCases (fun hw' => ?_) (fun j hw' => ?_) i₀ hw
    · refine ⟨wordProduct (Fin.init a) (Fin.init w), 1, fun x => ?_⟩
      have hinit : Fin.init (Function.update a (Fin.last k) x) = Fin.init a := by
        ext m; simp [Fin.init, Function.update_of_ne (Fin.castSucc_lt_last m).ne]
      change (if w (Fin.last k) then
        wordProduct (Fin.init (Function.update a (Fin.last k) x)) (Fin.init w) *
          Function.update a (Fin.last k) x (Fin.last k) else _) = _
      simp [hw', hinit]
    · obtain ⟨L, R, hLR⟩ := wordProduct_update_true (Fin.init a) (Fin.init w) j hw'
      have hlast : ∀ x : G, Function.update a j.castSucc x (Fin.last k) = a (Fin.last k) :=
        fun x => Function.update_of_ne (Fin.castSucc_lt_last j).ne.symm x a
      have hinit : ∀ x : G, Fin.init (Function.update a j.castSucc x) =
          Function.update (Fin.init a) j x := fun x => by
        ext m
        by_cases hm : m = j
        · subst hm; simp [Fin.init]
        · simp [Fin.init, Function.update_of_ne hm,
                Function.update_of_ne (fun h => hm (Fin.castSucc_inj.mp h))]
      cases hwl : w (Fin.last k)
      · refine ⟨L, R, fun x => ?_⟩
        change (if w (Fin.last k) then _ else wordProduct (Fin.init (Function.update a j.castSucc x)) (Fin.init w)) = _
        simp [hwl, hinit x, hLR x]
      · refine ⟨L, R * a (Fin.last k), fun x => ?_⟩
        change (if w (Fin.last k) then wordProduct (Fin.init (Function.update a j.castSucc x)) (Fin.init w) *
          Function.update a j.castSucc x (Fin.last k) else _) = _
        simp [hwl, hinit x, hlast x, hLR x, mul_assoc]

lemma pairMatches_group {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : ℕ} (u v : Fin k → Bool) (huv : u ≠ v) :
    pairMatches (G := G) u v * Fintype.card G = Fintype.card G ^ k := by
  have hex : ∃ i₀ : Fin k, u i₀ ≠ v i₀ := by
    by_contra h
    push Not at h
    exact huv (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hshift : ∀ x : G, pairMatches (G := G) u v =
      ∑ a : Fin k → G, if wordProduct (Function.update a i₀ (a i₀ * x)) u =
        wordProduct (Function.update a i₀ (a i₀ * x)) v then 1 else 0 := by
    intro x
    unfold pairMatches
    let e : (Fin k → G) ≃ (Fin k → G) :=
      { toFun := fun a => Function.update a i₀ (a i₀ * x)
        invFun := fun a => Function.update a i₀ (a i₀ * x⁻¹)
        left_inv := fun a => by
          ext j
          by_cases hj : j = i₀
          · subst hj; simp
          · simp [hj]
        right_inv := fun a => by
          ext j
          by_cases hj : j = i₀
          · subst hj; simp
          · simp [hj] }
    exact Fintype.sum_equiv e.symm _ _ (fun a => by simp [e])
  calc
    pairMatches (G := G) u v * Fintype.card G
        = ∑ _x : G, pairMatches (G := G) u v := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ = ∑ x : G, ∑ a : Fin k → G,
          if wordProduct (Function.update a i₀ (a i₀ * x)) u =
             wordProduct (Function.update a i₀ (a i₀ * x)) v then 1 else 0 :=
          Finset.sum_congr rfl fun x _ => hshift x
    _ = ∑ a : Fin k → G, ∑ x : G,
          if wordProduct (Function.update a i₀ (a i₀ * x)) u =
             wordProduct (Function.update a i₀ (a i₀ * x)) v then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ _a : Fin k → G, 1 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          cases hu : u i₀ <;> cases hv : v i₀
          · exact absurd (hu.trans hv.symm) hi₀
          · obtain ⟨L, R, hLR⟩ := wordProduct_update_true a v i₀ hv
            have hconst := wordProduct_update_false a u i₀ hu
            simp_rw [hconst, hLR]
            let x₀ : G := (L * a i₀)⁻¹ * wordProduct a u * R⁻¹
            rw [Finset.sum_eq_single x₀]
            · rw [if_pos]; dsimp [x₀]; group
            · intro x _ hne
              rw [if_neg]
              intro heq
              apply hne
              have : L * a i₀ * x * R = wordProduct a u := by
                simpa [mul_assoc] using heq.symm
              calc x = (L * a i₀)⁻¹ * (L * a i₀ * x * R) * R⁻¹ := by group
                _ = x₀ := by rw [this]
            · intro h; exact absurd (mem_univ x₀) h
          · obtain ⟨L, R, hLR⟩ := wordProduct_update_true a u i₀ hu
            have hconst := wordProduct_update_false a v i₀ hv
            simp_rw [hconst, hLR]
            let x₀ : G := (L * a i₀)⁻¹ * wordProduct a v * R⁻¹
            rw [Finset.sum_eq_single x₀]
            · rw [if_pos]; dsimp [x₀]; group
            · intro x _ hne
              rw [if_neg]
              intro heq
              apply hne
              have : L * a i₀ * x * R = wordProduct a v := by
                simpa [mul_assoc] using heq
              calc x = (L * a i₀)⁻¹ * (L * a i₀ * x * R) * R⁻¹ := by group
                _ = x₀ := by rw [this]
            · intro h; exact absurd (mem_univ x₀) h
          · exact absurd (hu.trans hv.symm) hi₀
    _ = Fintype.card G ^ k := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
              Fintype.card_fun, Fintype.card_fin]

end Mo420885Proof

theorem OMA.solution : type_of% @OMA.S_mo_420885.main := by
  intro F _ _ _ n k
  let A := Mat F n
  have h1 : ∀ j : ℕ,
      ((univ.filter (fun a : Fin k → A => hits a = j)).card : ℚ) / (Fintype.card A) ^ k =
      (∑ c ∈ univ.filter (fun c : Profile A => stateHits c = j), (weight k c : ℚ)) /
        (Fintype.card A) ^ k := by
    intro j
    congr 1
    have hsum := Mo420885Proof.sum_fun_hits (A := A) k (fun h => if h = j then (1 : ℚ) else 0)
    simp only [Finset.sum_boole] at hsum
    rw [hsum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
  have h2 : (∑ a : Fin k → A, (hits a : ℚ)) / (Fintype.card A) ^ k = transferMean A k := by
    unfold transferMean
    rw [Mo420885Proof.sum_fun_hits (A := A) k (fun h => (h : ℚ))]
  have h3 : (let μ := (∑ a : Fin k → A, (hits a : ℚ)) / (Fintype.card A) ^ k
      (∑ a : Fin k → A, ((hits a : ℚ) - μ) ^ 2) / (Fintype.card A) ^ k =
      (∑ c : Profile A, (weight k c : ℚ) * ((stateHits c : ℚ) - transferMean A k) ^ 2) /
        (Fintype.card A) ^ k) := by
    dsimp only
    rw [h2, Mo420885Proof.sum_fun_hits (A := A) k (fun h => ((h : ℚ) - transferMean A k) ^ 2)]
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_, ?_⟩
  · exact Mo420885Proof.union_bound_hits (A := A) k
  · exact Mo420885Proof.k2_mean_and_variance F n
  · exact Mo420885Proof.T_eq_rankRec F n
  · exact Mo420885Proof.G_eq_prod F n
  · intro u v huv
    exact Mo420885Proof.pairMatches_group (G := Aˣ) u v huv
