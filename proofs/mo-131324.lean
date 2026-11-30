import OMAStatements.S_mo_131324

-- Problem: mo-131324 (statement written in this run, statements/mo-131324.lean)
-- Credit: @julianibarz

open Finset

namespace OMA.Bloom131324

def covers {B : Type*} {N : ℕ} (S : Finset B) (X : Fin N → B) : Prop :=
  ∀ b ∈ S, ∃ i, X i = b

def covering {B : Type*} [Fintype B] [DecidableEq B] (N : ℕ) (S : Finset B) :
    Finset (Fin N → B) :=
  univ.filter (fun X => ∀ b ∈ S, ∃ i, X i = b)

lemma mem_covering {B : Type*} [Fintype B] [DecidableEq B] {N : ℕ} {S : Finset B}
    {X : Fin N → B} : X ∈ covering N S ↔ covers S X := by
  simp [covering, covers]

lemma filter_eq_covering {B : Type*} [Fintype B] [DecidableEq B] {N : ℕ} (S : Finset B)
    [DecidablePred (fun X : Fin N → B => ∀ b ∈ S, ∃ i, X i = b)] :
    univ.filter (fun X : Fin N → B => ∀ b ∈ S, ∃ i, X i = b) = covering N S := by
  ext X
  simp [mem_covering, covers]

lemma card_confined {B : Type*} [Fintype B] [DecidableEq B] (N : ℕ) (S : Finset B) :
    (univ.filter (fun X : Fin N → B => ∀ i, X i ∈ S)).card = S.card ^ N := by
  classical
  rw [← Fintype.card_subtype]
  let e : {X : Fin N → B // ∀ i, X i ∈ S} ≃ (Fin N → ↥S) :=
    { toFun := fun X i => ⟨X.1 i, X.2 i⟩
      invFun := fun X => ⟨fun i => (X i).1, fun i => (X i).2⟩
      left_inv := fun X => Subtype.ext rfl
      right_inv := fun X => funext fun i => Subtype.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_pi_const, Fintype.card_coe]

-- Apply inclusion-exclusion to the events that individual bins are empty.
lemma card_covering {B : Type*} [Fintype B] [DecidableEq B] (N : ℕ) (S : Finset B) :
    ((covering N S).card : ℝ) =
      ∑ j ∈ range (S.card + 1),
        (-1 : ℝ) ^ j * (S.card.choose j : ℝ) * ((Fintype.card B : ℝ) - j) ^ N := by
  classical
  let E : B → Finset (Fin N → B) := fun b => univ.filter (fun X => ∀ i, X i ≠ b)
  have he : (S.inf fun b => (E b)ᶜ) = covering N S := by
    ext X
    simp [mem_inf, E, mem_covering, covers]
  have hc (T : Finset B) : (T.inf E).card = (Fintype.card B - T.card) ^ N := by
    have hsets : T.inf E = univ.filter (fun X => ∀ i, X i ∈ Tᶜ) := by
      ext X
      simp only [mem_inf, E, mem_filter, mem_univ, true_and, mem_compl]
      constructor
      · intro h i hi
        exact h (X i) hi i rfl
      · intro h b hb i hi
        exact h i (hi.symm ▸ hb)
    rw [hsets, card_confined, card_compl]
  have h := inclusion_exclusion_sum_inf_compl (G := ℝ) S E (fun _ => (1 : ℝ))
  rw [he] at h
  simp only [sum_const, nsmul_eq_mul, mul_one, zsmul_eq_mul] at h
  push_cast at h
  rw [h]
  trans ∑ T ∈ S.powerset,
      (-1 : ℝ) ^ T.card * ((Fintype.card B : ℝ) - T.card) ^ N
  · refine sum_congr rfl fun T _ => ?_
    rw [hc, Nat.cast_pow, Nat.cast_sub (card_le_univ T)]
  · rw [sum_powerset_apply_card
      (fun j => (-1 : ℝ) ^ j * ((Fintype.card B : ℝ) - (j : ℝ)) ^ N)]
    refine sum_congr rfl fun j _ => ?_
    rw [nsmul_eq_mul]
    ring

lemma fixed_query (m N : ℕ) (hm : 0 < m) (S : Finset (Fin m)) :
    ((univ.filter (fun X : Fin N → Fin m => ∀ b ∈ S, ∃ i, X i = b)).card : ℝ) /
        (m : ℝ) ^ N =
      ∑ j ∈ range (S.card + 1),
        (-1 : ℝ) ^ j * (S.card.choose j : ℝ) * (1 - (j : ℝ) / m) ^ N := by
  rw [filter_eq_covering, card_covering, Fintype.card_fin, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_div_assoc, ← div_pow]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [sub_div, div_self hm']

-- Swap each pair of entries when either is the distinguished bin.
def swapAt {B : Type*} [DecidableEq B] {N : ℕ} (b : B)
    (p : (Fin N → B) × (Fin N → B)) : (Fin N → B) × (Fin N → B) :=
  (fun i => if p.1 i = b ∨ p.2 i = b then p.2 i else p.1 i,
   fun i => if p.1 i = b ∨ p.2 i = b then p.1 i else p.2 i)

lemma swapAt_injective {B : Type*} [DecidableEq B] {N : ℕ} (b : B) :
    Function.Injective (@swapAt B _ N b) := by
  apply Function.Involutive.injective
  intro p
  apply Prod.ext
  all_goals
    funext i
    by_cases h : p.1 i = b ∨ p.2 i = b
    · have hs := or_comm.mp h
      simp [swapAt, h, hs]
    · simp [swapAt, h]

lemma bound_step (m N : ℕ) (hm : 0 < m) (S : Finset (Fin m)) (b : Fin m) (hb : b ∉ S) :
    ((covering N (insert b S)).card : ℝ) / (m : ℝ) ^ N ≤
      ((covering N S).card : ℝ) / (m : ℝ) ^ N * (1 - (1 - 1 / (m : ℝ)) ^ N) := by
  classical
  let A : Finset (Fin N → Fin m) := univ.filter (fun X => ∀ i, X i ≠ b)
  let C := covering N S
  have hA : A.card = (m - 1) ^ N := by
    have he : A = univ.filter (fun X : Fin N → Fin m => ∀ i, X i ∈ ({b} : Finset (Fin m))ᶜ) := by
      ext X
      simp [A]
    rw [he, card_confined, card_compl, card_singleton, Fintype.card_fin]
  have hmul : C.card * A.card ≤ (C ∩ A).card * m ^ N := by
    have htotal : (univ : Finset (Fin N → Fin m)).card = m ^ N := by
      simp
    rw [← htotal, ← card_product, ← card_product]
    refine card_le_card_of_injOn (swapAt b) ?_ (swapAt_injective b).injOn
    intro p hp
    have hp' : p.1 ∈ C ∧ p.2 ∈ A := mem_product.mp hp
    have h2 : ∀ i, p.2 i ≠ b := (mem_filter.mp hp'.2).2
    refine mem_product.mpr ⟨mem_inter.mpr ⟨?_, ?_⟩, mem_univ _⟩
    · apply mem_covering.mpr
      intro a ha
      obtain ⟨i, hi⟩ := mem_covering.mp hp'.1 a ha
      have h1 : p.1 i ≠ b := by
        rw [hi]
        exact fun h => hb (h ▸ ha)
      refine ⟨i, ?_⟩
      change (if p.1 i = b ∨ p.2 i = b then p.2 i else p.1 i) = a
      exact (if_neg (not_or.mpr ⟨h1, h2 i⟩)).trans hi
    · apply mem_filter.mpr
      refine ⟨mem_univ _, fun i => ?_⟩
      by_cases h : p.1 i = b
      · simpa [swapAt, h] using h2 i
      · simp [swapAt, h, h2 i]
  have hsum : (covering N (insert b S)).card + (C ∩ A).card = C.card := by
    have h₁ : C.filter (fun X => ∀ i, X i ≠ b) = C ∩ A := by
      ext X
      simp [A]
    have h₂ : C.filter (fun X => ¬∀ i, X i ≠ b) = covering N (insert b S) := by
      ext X
      simp [C, mem_covering, covers, and_comm]
    rw [← h₁, ← h₂, add_comm]
    exact card_filter_add_card_filter_not _
  let d : ℝ := (m : ℝ) ^ N
  have hd : 0 < d := by dsimp [d]; positivity
  have hr : ((covering N (insert b S)).card : ℝ) = (C.card : ℝ) - (C ∩ A).card := by
    have h : ((covering N (insert b S)).card : ℝ) + (C ∩ A).card = C.card := by
      exact_mod_cast hsum
    linarith
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hratio : (A.card : ℝ) / d = (1 - 1 / (m : ℝ)) ^ N := by
    rw [hA, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    dsimp [d]
    rw [← div_pow, sub_div, div_self hm']
  have hmul' : (C.card : ℝ) * A.card ≤ (C ∩ A).card * d := by
    dsimp [d]
    exact_mod_cast hmul
  have hstep : ((covering N (insert b S)).card : ℝ) ≤ (C.card : ℝ) * (1 - (A.card : ℝ) / d) := by
    rw [hr, mul_sub, mul_one, ← mul_div_assoc]
    exact sub_le_sub_left ((div_le_iff₀ hd).2 hmul') _
  calc
    ((covering N (insert b S)).card : ℝ) / d ≤ (C.card : ℝ) * (1 - (A.card : ℝ) / d) / d :=
      div_le_div_of_nonneg_right hstep hd.le
    _ = (C.card : ℝ) / d * (1 - (1 - 1 / (m : ℝ)) ^ N) := by rw [hratio]; ring

lemma fixed_bound (m N : ℕ) (hm : 0 < m) (S : Finset (Fin m)) :
    ((univ.filter (fun X : Fin N → Fin m => ∀ b ∈ S, ∃ i, X i = b)).card : ℝ) /
        (m : ℝ) ^ N ≤ (1 - (1 - 1 / (m : ℝ)) ^ N) ^ S.card := by
  classical
  rw [filter_eq_covering]
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hd : 0 < (m : ℝ) ^ N := by positivity
  have hp : 0 ≤ (1 - (1 - 1 / (m : ℝ)) ^ N) := by
    apply sub_nonneg.mpr
    apply pow_le_one₀
    · exact sub_nonneg.mpr (div_le_one (by positivity) |>.2 hm')
    · linarith [show 0 ≤ 1 / (m : ℝ) by positivity]
  induction S using Finset.induction_on with
  | empty =>
    have he : covering N (∅ : Finset (Fin m)) = univ := by
      ext X
      simp [mem_covering, covers]
    rw [he, card_univ, Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow, card_empty,
      pow_zero, div_self hd.ne']
  | insert b S hb ih =>
    rw [card_insert_of_notMem hb, pow_succ]
    exact (bound_step m N hm S b hb).trans (mul_le_mul_of_nonneg_right ih hp)

def occupied {B : Type*} [DecidableEq B] {N : ℕ} (X : Fin N → B) : Finset B :=
  univ.image X

lemma mem_occupied {B : Type*} [DecidableEq B] {N : ℕ} {X : Fin N → B} {b : B} :
    b ∈ occupied X ↔ ∃ i, X i = b := by
  simp [occupied]

def positiveQuery {B : Type*} {N k : ℕ} (p : (Fin N → B) × (Fin k → B)) : Prop :=
  ∀ j, ∃ i, p.1 i = p.2 j

-- Once the occupied set is fixed, the placement and query can both be viewed as maps into it.
lemma card_query_fiber {B : Type*} [Fintype B] [DecidableEq B] (N k : ℕ) (S : Finset B)
    [DecidablePred (fun p : (Fin N → B) × (Fin k → B) =>
      positiveQuery p ∧ occupied p.1 = S)] :
    (univ.filter (fun p : (Fin N → B) × (Fin k → B) =>
      positiveQuery p ∧ occupied p.1 = S)).card =
      (covering N (univ : Finset ↥S)).card * S.card ^ k := by
  classical
  rw [← Fintype.card_subtype]
  let P := {p : (Fin N → B) × (Fin k → B) // positiveQuery p ∧ occupied p.1 = S}
  let Q := ↥(covering N (univ : Finset ↥S)) × (Fin k → ↥S)
  let e : P ≃ Q := by
    let forward : P → Q := by
      intro p
      have hmem (b : B) : b ∈ occupied p.val.1 ↔ b ∈ S := by rw [p.2.2]
      let X : Fin N → ↥S := fun i => ⟨p.1.1 i, (hmem _).mp (mem_occupied.mpr ⟨i, rfl⟩)⟩
      let q : Fin k → ↥S := fun j => ⟨p.1.2 j, (hmem _).mp (mem_occupied.mpr (p.2.1 j))⟩
      refine (⟨X, mem_covering.mpr ?_⟩, q)
      intro b _
      obtain ⟨i, hi⟩ := mem_occupied.mp ((hmem _).mpr b.2)
      exact ⟨i, Subtype.ext hi⟩
    let backward : Q → P := fun p =>
      let X : Fin N → B := fun i => (p.1.1 i).1
      let q : Fin k → B := fun j => (p.2 j).1
      ⟨(X, q), by
        have h := mem_covering.mp p.1.2
        constructor
        · intro j
          obtain ⟨i, hi⟩ := h (p.2 j) (mem_univ _)
          exact ⟨i, congrArg Subtype.val hi⟩
        · ext b
          rw [mem_occupied]
          constructor
          · rintro ⟨i, rfl⟩
            exact (p.1.1 i).2
          · intro hb
            obtain ⟨i, hi⟩ := h ⟨b, hb⟩ (mem_univ _)
            exact ⟨i, congrArg Subtype.val hi⟩⟩
    refine ⟨forward, backward, ?_, ?_⟩
    · intro p
      exact Subtype.ext (Prod.ext rfl rfl)
    · intro p
      exact Prod.ext (Subtype.ext (funext fun i => Subtype.ext rfl))
        (funext fun j => Subtype.ext rfl)
  rw [Fintype.card_congr e]
  simp only [Q, Fintype.card_prod, Fintype.card_coe, Fintype.card_pi_const]

lemma exact_query (m N k : ℕ) (_hm : 0 < m) :
    ((univ.filter
        (fun p : (Fin N → Fin m) × (Fin k → Fin m) => ∀ j, ∃ i, p.1 i = p.2 j)).card : ℝ) /
        (m : ℝ) ^ (N + k) =
      ∑ r ∈ range (m + 1),
        (m.choose r : ℝ) *
          (∑ j ∈ range (r + 1),
            (-1 : ℝ) ^ j * (r.choose j : ℝ) * (((r : ℝ) - j) / m) ^ N) *
          ((r : ℝ) / m) ^ k := by
  classical
  let U : Finset (Fin m) := univ
  let H := univ.filter (fun p : (Fin N → Fin m) × (Fin k → Fin m) => positiveQuery p)
  have hf : univ.filter
      (fun p : (Fin N → Fin m) × (Fin k → Fin m) => ∀ j, ∃ i, p.1 i = p.2 j) = H := by
    ext p
    change p ∈ univ.filter _ ↔ p ∈ univ.filter (fun p => positiveQuery p)
    constructor
    · intro hp
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
    · intro hp
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
  rw [hf]
  have hpartition : H.card =
      ∑ S ∈ U.powerset, (univ.filter (fun p : (Fin N → Fin m) × (Fin k → Fin m) =>
        positiveQuery p ∧ occupied p.1 = S)).card := by
    rw [card_eq_sum_card_fiberwise (t := U.powerset) (f := fun p => occupied p.1)
      (fun p _ => mem_powerset.mpr (subset_univ _))]
    refine sum_congr rfl fun S _ => congrArg card ?_
    ext p
    simp [H]
  have hcounts : (H.card : ℝ) = ∑ S ∈ U.powerset,
      (∑ j ∈ range (S.card + 1), (-1 : ℝ) ^ j * (S.card.choose j : ℝ) *
        ((S.card : ℝ) - j) ^ N) * (S.card : ℝ) ^ k := by
    rw [hpartition, Nat.cast_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [card_query_fiber, Nat.cast_mul, Nat.cast_pow, card_covering, card_univ, Fintype.card_coe]
  rw [hcounts, sum_powerset_apply_card (fun r =>
    (∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * (r.choose j : ℝ) * ((r : ℝ) - j) ^ N) *
      (r : ℝ) ^ k)]
  have hU : U.card = m := by simp [U]
  rw [hU, sum_div]
  refine sum_congr rfl fun r _ => ?_
  have hinner : (∑ j ∈ range (r + 1),
      (-1 : ℝ) ^ j * (r.choose j : ℝ) * (((r : ℝ) - j) / m) ^ N) =
      (∑ j ∈ range (r + 1),
        (-1 : ℝ) ^ j * (r.choose j : ℝ) * ((r : ℝ) - j) ^ N) / (m : ℝ) ^ N := by
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [div_pow, mul_div_assoc]
  rw [hinner, div_pow (r : ℝ), nsmul_eq_mul, pow_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

open Real Set

noncomputable def logDifference (x : ℝ) : ℝ := x * log x - (1 - x) * log (1 - x)

lemma logDifference_deriv {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    deriv logDifference x = log (x * (1 - x)) + 2 := by
  have ha := hasDerivAt_mul_log hx.ne'
  have hb := (hasDerivAt_mul_log (sub_pos.mpr hx').ne').comp x
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
  have hd : HasDerivAt logDifference _ x := ha.sub hb
  rw [hd.deriv, log_mul hx.ne' (sub_pos.mpr hx').ne']
  ring

-- The function is strictly convex between its two zeros on this interval.
lemma logDifference_neg {x : ℝ} (hx : 0 < x) (hx' : x < 1 / 2) :
    logDifference x < 0 := by
  have hconv : StrictConvexOn ℝ (Icc 0 (1 / 2)) logDifference := by
    apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _)
    · unfold logDifference
      fun_prop
    · rw [interior_Icc]
      intro a ha b hb hab
      rw [logDifference_deriv ha.1 (by linarith [ha.2]),
        logDifference_deriv hb.1 (by linarith [hb.2])]
      have hap : 0 < a * (1 - a) := mul_pos ha.1 (by linarith [ha.2])
      have hbp : 0 < b * (1 - b) := mul_pos hb.1 (by linarith [hb.2])
      have hprod : a * (1 - a) < b * (1 - b) := by
        nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < 1 - a - b by linarith [ha.2, hb.2])]
      linarith [(log_lt_log_iff hap hbp).2 hprod]
  have h := @hconv.2 (0 : ℝ) (by norm_num) (1 / 2) (by norm_num)
    (by norm_num) (1 - 2 * x) (2 * x) (by linarith) (by linarith) (by ring)
  have hm : (2 * x) * (1 / 2) = x := by ring
  have hend : logDifference (1 / 2) = 0 := by
    unfold logDifference
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self]
  have hz : logDifference 0 = 0 := by simp [logDifference]
  simpa only [smul_eq_mul, hm, hz, hend, mul_zero, zero_add] using h

noncomputable def logProduct (x : ℝ) : ℝ := log x * log (1 - x)

lemma logProduct_lt_half_left :
    StrictMonoOn logProduct (Ioc 0 (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) ?_ ?_
  · apply ContinuousOn.mul
    · exact continuousOn_log.mono (fun x hx => hx.1.ne')
    · exact continuousOn_log.comp (by fun_prop) (fun x hx => (sub_pos.mpr (by linarith [hx.2])).ne')
  · rw [interior_Ioc]
    intro x hx
    have hy : 0 < 1 - x := by linarith [hx.2]
    have ha := hasDerivAt_log hx.1.ne'
    have hb := (hasDerivAt_log hy.ne').comp x
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
    have hder : deriv logProduct x = -logDifference x / (x * (1 - x)) := by
      have hd : HasDerivAt logProduct _ x := ha.mul hb
      rw [hd.deriv]
      simp only [logDifference]
      field_simp [hx.1.ne', hy.ne']
      ring
    rw [hder]
    exact div_pos (neg_pos.mpr (logDifference_neg hx.1 hx.2)) (mul_pos hx.1 hy)

lemma logProduct_strict {x : ℝ} (hx : 0 < x) (hx' : x < 1) (hne : x ≠ 1 / 2) :
    logProduct x < logProduct (1 / 2) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact logProduct_lt_half_left ⟨hx, h.le⟩ (by norm_num) h
  · have hs : logProduct (1 - x) = logProduct x := by
      unfold logProduct
      rw [show (1 : ℝ) - (1 - x) = x by ring, mul_comm]
    rw [← hs]
    exact logProduct_lt_half_left ⟨by linarith, by linarith⟩ (by norm_num) (by linarith)

lemma minimum (c k : ℝ) (hc : 0 < c) (hk : 0 < k) :
    (1 / 2 : ℝ) ^ (log 2 / c) ≤ (1 - exp (-c * k)) ^ k ∧
      ((1 - exp (-c * k)) ^ k = (1 / 2 : ℝ) ^ (log 2 / c) ↔ k = log 2 / c) := by
  let x := exp (-c * k)
  have hx : 0 < x := exp_pos _
  have hx' : x < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hk)
  have hklog : log x = -c * k := log_exp _
  have hhalf : log (1 / 2 : ℝ) = -log 2 := by
    rw [log_div (by norm_num) (by norm_num), log_one, zero_sub]
  have harg : x = 1 / 2 ↔ k = log 2 / c := by
    constructor
    · intro h
      rw [h, hhalf] at hklog
      apply (eq_div_iff hc.ne').2
      linarith
    · intro h
      apply (log_injOn_pos hx (by norm_num : 0 < (1 / 2 : ℝ)))
      rw [hhalf, hklog, h]
      field_simp
  have hl : log ((1 / 2 : ℝ) ^ (log 2 / c)) = -logProduct (1 / 2) / c := by
    rw [log_rpow (by norm_num), logProduct, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hhalf]
    ring
  have hr : log ((1 - x) ^ k) = -logProduct x / c := by
    rw [log_rpow (sub_pos.mpr hx'), logProduct, hklog]
    field_simp
  have hp : 0 < (1 / 2 : ℝ) ^ (log 2 / c) := rpow_pos_of_pos (by norm_num) _
  have hq : 0 < (1 - x) ^ k := rpow_pos_of_pos (sub_pos.mpr hx') _
  change (1 / 2 : ℝ) ^ (log 2 / c) ≤ (1 - x) ^ k ∧
    ((1 - x) ^ k = (1 / 2 : ℝ) ^ (log 2 / c) ↔ k = log 2 / c)
  by_cases he : x = 1 / 2
  · have hEq : (1 - x) ^ k = (1 / 2 : ℝ) ^ (log 2 / c) := by
      apply log_injOn_pos hq hp
      rw [hl, hr, he]
    exact ⟨hEq.ge, iff_of_true hEq (harg.mp he)⟩
  · have hlt : (1 / 2 : ℝ) ^ (log 2 / c) < (1 - x) ^ k := by
      apply (log_lt_log_iff hp hq).mp
      rw [hl, hr]
      exact div_lt_div_of_pos_right (neg_lt_neg (logProduct_strict hx hx' he)) hc
    exact ⟨hlt.le, iff_of_false hlt.ne' (fun h => he (harg.mpr h))⟩
end OMA.Bloom131324

theorem OMA.solution : type_of% @OMA.S_mo_131324.main := by
  exact ⟨Bloom131324.fixed_query, Bloom131324.fixed_bound, Bloom131324.exact_query,
    Bloom131324.minimum⟩
