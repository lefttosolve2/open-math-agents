import OMAStatements.S_mo_392146
import Mathlib

namespace OMA.X_mo_392146
open scoped BigOperators Classical Matrix
open OMA.S_mo_392146

private noncomputable def indicator (P : Prop) : ℝ := if P then 1 else 0

private noncomputable def avg {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card A

private theorem avg_mono {A : Type*} [Fintype A] {f g : A → ℝ}
    (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

private theorem avg_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    avg (fun a => f a + g a) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

private theorem avg_sum {A I : Type*} [Fintype A] [Fintype I] (f : I → A → ℝ) :
    avg (fun a => ∑ i, f i a) = ∑ i, avg (f i) := by
  simp only [avg, Finset.sum_div]
  exact Finset.sum_comm

private theorem indicator_mul (P Q : Prop) :
    indicator P * indicator Q = indicator (P ∧ Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [indicator, hp, hq]

private theorem indicator_mono {P Q : Prop} (h : P → Q) : indicator P ≤ indicator Q := by
  by_cases hp : P
  · simp [indicator, hp, h hp]
  · by_cases hq : Q <;> simp [indicator, hp, hq]

private theorem avg_zero_fiber {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (f : A →+ B) (h : Function.Surjective f) :
    avg (fun a => indicator (f a = 0)) = (Fintype.card B : ℝ)⁻¹ := by
  classical
  choose s hs using h
  let K := {a : A // f a = 0}
  let e : A ≃ K × B :=
    { toFun := fun a => (⟨a - s (f a), by simp [hs]⟩, f a)
      invFun := fun z => z.1.val + s z.2
      left_inv := fun a => sub_add_cancel _ _
      right_inv := by
        rintro ⟨⟨a, ha⟩, b⟩
        have hh : f (a + s b) = b := by simp [ha, hs]
        apply Prod.ext
        · apply Subtype.ext
          change a + s b - s (f (a + s b)) = a
          rw [hh, add_sub_cancel_right]
        · exact hh }
  have hc : (Fintype.card A : ℝ) = (Fintype.card K : ℝ) * Fintype.card B := by
    exact_mod_cast (Fintype.card_congr e).trans (Fintype.card_prod K B)
  have hsum : (∑ a : A, indicator (f a = 0)) = (Fintype.card K : ℝ) := by
    rw [show (∑ a : A, indicator (f a = 0)) =
        ∑ a ∈ Finset.univ.filter (fun a => f a = 0), (1 : ℝ) by
      rw [Finset.sum_filter]
      rfl]
    simp [K, Fintype.card_subtype]
  have hA : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
  have hB : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  rw [avg, hsum, div_eq_iff hA.ne', hc]
  -- The two orders of the scalar factors express the same fiber size.
  field_simp

section Field
variable {p n : ℕ} [Fact p.Prime]

private abbrev V (p n : ℕ) := Fin n → ZMod p
private abbrev Row (p n : ℕ) := Fin (n + 1) → ZMod p

private def normVec (v : V p n) : Row p n := Fin.cons 1 v

private theorem normVec_ne_zero (v : V p n) : normVec v ≠ 0 := by
  intro h
  have hh := congrFun h 0
  change (1 : ZMod p) = 0 at hh
  exact one_ne_zero hh

private def obs (x : Assignment n) (v : V p n) : Input p n →+ Row p n where
  toFun D := selected D x *ᵥ normVec v
  map_zero' := by
    have hz : selected (0 : Input p n) x = 0 := by
      ext i j
      change (0 : ZMod p) + (if x i then 0 else 0) = 0
      simp
    simp [hz]
  map_add' D E := by
    have hm : selected (D + E) x = selected D x + selected E x := by
      ext i j
      change (D.1 i j + E.1 i j) + (if x i then D.2 i j + E.2 i j else 0) =
        (D.1 i j + if x i then D.2 i j else 0) + (E.1 i j + if x i then E.2 i j else 0)
      cases x i <;> simp <;> abel
    rw [hm, Matrix.add_mulVec]

private theorem obs_entry (x : Assignment n) (v : V p n) (D : Input p n) (i : Fin (n + 1)) :
    obs x v D i = (D.1 i + if x i then D.2 i else 0) ⬝ᵥ normVec v := by
  change (selected D x i) ⬝ᵥ normVec v = _
  congr 1
  ext j
  cases h : x i <;> simp [selected, h, Pi.add_apply]

private theorem obs_surj (x : Assignment n) (v : V p n) : Function.Surjective (obs x v) := by
  intro t
  refine ⟨⟨fun i => Pi.single 0 (t i), 0⟩, ?_⟩
  ext i
  rw [obs_entry]
  change (Pi.single 0 (t i) + (if x i then 0 else 0)) ⬝ᵥ normVec v = t i
  simp [single_dotProduct, normVec]

private theorem pair_surj (x y : Assignment n) (v w : V p n) (hv : v ≠ w) :
    Function.Surjective ((obs x v).prod (obs y w)) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ w j := by
    by_contra! h
    exact hv (funext h)
  have hn : w j - v j ≠ 0 := sub_ne_zero.mpr hj.symm
  rintro ⟨f, g⟩
  let c (i : Fin (n + 1)) := (g i - f i) / (w j - v j)
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p) :=
    fun i => Pi.single 0 (f i - c i * v j) + Pi.single j.succ (c i)
  refine ⟨⟨A, 0⟩, ?_⟩
  apply Prod.ext
  · ext i
    change obs x v (A, 0) i = f i
    rw [obs_entry]
    change (A i + (if x i then 0 else 0)) ⬝ᵥ normVec v = f i
    simp [A, add_dotProduct, single_dotProduct, normVec]
  · ext i
    change obs y w (A, 0) i = g i
    rw [obs_entry]
    change (A i + (if y i then 0 else 0)) ⬝ᵥ normVec w = g i
    simp only [ite_self, add_zero, A, add_dotProduct, single_dotProduct, normVec,
      Fin.cons_zero, Fin.cons_succ, mul_one]
    have hdiv : c i * (w j - v j) = g i - f i := div_mul_cancel₀ _ hn
    linear_combination hdiv

private def oneEntry (y : Assignment n) (v : V p n) (j : Fin (n + 1)) :
    Input p n →+ ZMod p :=
  { toFun := fun D => obs y v D j
    map_zero' := by rw [map_zero]; rfl
    map_add' := by intro D E; rw [map_add]; rfl }

private theorem extra_surj (x y : Assignment n) (v : V p n) (j : Fin (n + 1))
    (hj : x j ≠ y j) : Function.Surjective ((obs x v).prod (oneEntry y v j)) := by
  rintro ⟨f, g⟩
  let a (i : Fin (n + 1)) := if i = j ∧ x j = true then g else f i
  let b (i : Fin (n + 1)) := if i = j then (if x j then f j - g else g - f j) else 0
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p) := fun i => Pi.single 0 (a i)
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p) := fun i => Pi.single 0 (b i)
  refine ⟨⟨A,B⟩, ?_⟩
  have entry (z : Assignment n) (i : Fin (n + 1)) :
      obs z v (A, B) i = a i + if z i then b i else 0 := by
    rw [obs_entry]
    cases z i <;> simp [A, B, add_dotProduct, single_dotProduct, normVec]
  apply Prod.ext
  · ext i
    change obs x v (A, B) i = f i
    rw [entry]
    by_cases hi : i = j
    · subst i
      cases hx : x j <;> simp [a, b, hx]
    · simp [a, b, hi]
  · change obs y v (A, B) j = g
    rw [entry]
    cases hx : x j <;> cases hy : y j <;> simp_all [a, b]

private noncomputable def q (p n : ℕ) : ℝ := ((p : ℝ) ^ (n+1))⁻¹

private theorem obs_avg (x : Assignment n) (v : V p n) :
    avg (fun D => indicator (obs x v D = 0)) = q p n := by
  rw [avg_zero_fiber _ (obs_surj x v)]
  simp [q]

private theorem pair_avg (x y : Assignment n) (v w : V p n) (hv : v ≠ w) :
    avg (fun D => indicator (obs x v D = 0 ∧ obs y w D = 0)) = q p n ^ 2 := by
  have he (D : Input p n) :
      ((obs x v).prod (obs y w)) D = 0 ↔ obs x v D = 0 ∧ obs y w D = 0 := by
    exact Prod.ext_iff
  simp_rw [← he]
  rw [avg_zero_fiber _ (pair_surj x y v w hv)]
  simp [q, Nat.cast_mul, pow_two]

private theorem extra_avg (x y : Assignment n) (v : V p n) (hxy : x ≠ y) :
    avg (fun D => indicator (obs x v D = 0 ∧ obs y v D = 0)) ≤ q p n / p := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
    by_contra! h
    exact hxy (funext h)
  have he (D : Input p n) : obs x v D = 0 ∧ obs y v D = 0 →
      ((obs x v).prod (oneEntry y v j)) D = 0 := by
    intro h
    exact Prod.ext h.1 (congrFun h.2 j)
  calc
    _ ≤ avg (fun D => indicator (((obs x v).prod (oneEntry y v j)) D = 0)) :=
      avg_mono fun D => indicator_mono (he D)
    _ = _ := by
      rw [avg_zero_fiber _ (extra_surj x y v j hj)]
      simp [q, div_eq_mul_inv, mul_comm]

private theorem q_pos : 0 < q p n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact inv_pos.mpr (pow_pos hp _)

private theorem q_nonneg : 0 ≤ q p n := q_pos.le

private theorem pair_bound {S : Finset (Assignment n)} (z w : S × V p n) :
    avg (fun D => indicator (obs z.1.val z.2 D = 0 ∧ obs w.1.val w.2 D = 0)) ≤
      (if z = w then q p n else 0) + (if z.2 = w.2 then q p n / p else 0) + q p n ^ 2 := by
  by_cases h : z = w
  · subst w
    simp only [and_self, obs_avg, if_pos]
    have hn : 0 ≤ q p n / p := div_nonneg q_nonneg (Nat.cast_nonneg _)
    linarith [sq_nonneg (q p n)]
  · by_cases hv : z.2 = w.2
    · have hx : z.1.val ≠ w.1.val := by
        intro he
        exact h (Prod.ext (Subtype.ext he) hv)
      rw [hv]
      have hb := extra_avg z.1.val w.1.val w.2 hx
      simp only [if_neg h, if_true, zero_add]
      linarith [sq_nonneg (q p n)]
    · rw [pair_avg z.1.val w.1.val z.2 w.2 hv]
      simp [h, hv]

private noncomputable def hits (S : Finset (Assignment n)) (D : Input p n) : ℝ :=
  ∑ z : S × V p n, indicator (obs z.1.val z.2 D = 0)

private theorem witness_card (S : Finset (Assignment n)) (hS : S.card = p) :
    (Fintype.card (S × V p n) : ℝ) = (p : ℝ) ^ (n+1) := by
  simp [hS, pow_succ, mul_comm]

private theorem hits_mean (S : Finset (Assignment n)) (hS : S.card = p) :
    avg (hits (p := p) S) = 1 := by
  unfold hits
  rw [avg_sum]
  simp only [obs_avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, witness_card S hS]
  exact mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

private theorem bound_fixed (S : Finset (Assignment n)) (hS : S.card = p) (z : S × V p n) :
    (∑ w : S × V p n,
      ((if z = w then q p n else 0) + (if z.2 = w.2 then q p n / p else 0) + q p n ^ 2))
      = 3 * q p n := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have ha : (∑ w : S × V p n, if z = w then q p n else 0) = q p n := by simp
  have hb : (∑ w : S × V p n, if z.2 = w.2 then q p n / p else 0) = q p n := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, hS, nsmul_eq_mul]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
  rw [ha, hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, witness_card S hS]
  have hn : (p : ℝ) ^ (n+1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  unfold q
  field_simp
  <;> ring

private theorem hits_square (S : Finset (Assignment n)) (hS : S.card = p) :
    avg (fun D : Input p n => (hits S D)^2) ≤ 3 := by
  simp only [hits, pow_two, Finset.sum_mul_sum]
  rw [avg_sum]
  calc
    _ ≤ ∑ z : S × V p n, 3 * q p n := by
      apply Finset.sum_le_sum
      intro z _
      rw [avg_sum, ← bound_fixed S hS z]
      apply Finset.sum_le_sum
      intro w _
      simp only [indicator_mul]
      exact pair_bound z w
    _ = 3 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, witness_card S hS]
      have hn : (p : ℝ) ^ (n+1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      unfold q
      field_simp

private theorem support_hits (S : Finset (Assignment n)) (D : Input p n) :
    hits S D * indicator (∃ x ∈ S, (selected D x).det = 0) = hits S D := by
  by_cases h : ∃ x ∈ S, (selected D x).det = 0
  · simp [indicator, h]
  · have hz : hits S D = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      have hh : obs z.1.val z.2 D ≠ 0 := by
        intro he
        exact h ⟨z.1.val, z.1.property,
          Matrix.exists_mulVec_eq_zero_iff.mp ⟨normVec z.2, normVec_ne_zero z.2, he⟩⟩
      simp [indicator, hh]
    simp [hz]

end Field

private theorem support_average {A : Type*} [Fintype A] [Nonempty A]
    (X : A → ℝ) (P : A → Prop)
    (h1 : avg X = 1) (h2 : avg (fun a => (X a)^2) ≤ 3)
    (hP : ∀ a, X a * indicator (P a) = X a) :
    (1 / 3 : ℝ) ≤ avg (fun a => indicator (P a)) := by
  classical
  let c : ℝ := Fintype.card A
  have hc : 0 < c := by
    change 0 < (Fintype.card A : ℝ)
    exact_mod_cast Fintype.card_pos (α := A)
  have hs : (∑ a, X a) = c := by
    have h := (div_eq_iff hc.ne').mp h1
    simpa using h
  have hsq : (∑ a, (X a)^2) ≤ 3 * c := (div_le_iff₀ hc).mp h2
  have hi (a : A) : (indicator (P a))^2 = indicator (P a) := by
    by_cases ha : P a <;> simp [indicator, ha]
  have hn : 0 ≤ ∑ a, indicator (P a) :=
    Finset.sum_nonneg fun a _ => by by_cases ha : P a <;> simp [indicator, ha]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ X (fun a => indicator (P a))
  simp only [hP, hi, hs] at hcs
  have hb := hcs.trans (mul_le_mul_of_nonneg_right hsq hn)
  have hh : c ≤ 3 * ∑ a, indicator (P a) := by
    apply (mul_le_mul_iff_right₀ hc).mp
    calc
      c * c = c ^ 2 := by ring
      _ ≤ (3 * c) * ∑ a, indicator (P a) := hb
      _ = c * (3 * ∑ a, indicator (P a)) := by ring
  apply (le_div_iff₀ hc).mpr
  linarith

set_option maxHeartbeats 1000000 in
private theorem solve (p n : ℕ) [Fact p.Prime] (hp : p ≤ 2^(n+1)) :
    (∃ S : Finset (Assignment n), S.card = p) ∧
      ∀ S : Finset (Assignment n), S.card = p → (1/3 : ℝ) ≤ success (p := p) S := by
  constructor
  · have h : p ≤ (Finset.univ : Finset (Assignment n)).card := by
      simpa [Assignment, Fintype.card_fun] using hp
    obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq h
    exact ⟨S, hS⟩
  · intro S hS
    have he : success (p := p) S = avg (fun D : Input p n =>
        indicator (∃ x ∈ S, (selected D x).det = 0)) := by
      unfold success avg
      congr 1
      apply Finset.sum_congr rfl
      intro D _
      by_cases ht : ∃ x ∈ S, (selected D x).det = 0 <;> simp [indicator, ht]
    rw [he]
    exact support_average (hits (p := p) S)
      (fun D : Input p n => ∃ x ∈ S, (selected D x).det = 0)
      (hits_mean S hS) (hits_square S hS) (support_hits S)

end OMA.X_mo_392146

open OMA.X_mo_392146 in
theorem OMA.solution : type_of% @OMA.S_mo_392146.main := by
  exact solve
