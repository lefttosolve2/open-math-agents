import OMAStatements.S_mo_316116

open OMA.S_mo_316116

private theorem moved (b : SphereInf) : antipode b ≠ b := by
  intro h
  have hz : b.val = fun _ => 0 := by
    funext i
    have hi : -b.val i = b.val i := congrArg (fun x : SphereInf => x.val i) h
    linarith
  have hsum := b.property.2
  simp [hz] at hsum

private theorem swapInput {X : Type} [TopologicalSpace X] {q : ℕ}
    (w : W) (a c : Co X q) :
    balancedInput (w ∘ antipode) a c = balancedInput w c a := by
  unfold balancedInput
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span (show ∃ (v : W) (d e : Co X q),
      pureInput (w ∘ antipode) a c - pureInput w c a =
      pureInput (v ∘ antipode) d e - pureInput v e d from ⟨w, a, c, rfl⟩))

open scoped TensorProduct
open Polynomial

private theorem twiceK (a : K) : a + a = 0 := by
  fin_cases a <;> decide

private theorem decompose (r : Cell) : r = r.1 • gen + r.2 • act gen := by
  change r = r.1 • ((1,0) : Cell) + r.2 • ((0,1) : Cell)
  ext <;> simp

private theorem exactAug : LinearMap.range boundary = LinearMap.ker aug := by
  ext r
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨a,b⟩, rfl⟩
    change (a+b) + (b+a) = 0
    rw [add_comm b a, twiceK]
  · intro h
    change r.1 + r.2 = 0 at h
    have he : r.1 = r.2 := add_right_cancel (h.trans (twiceK r.2).symm)
    refine ⟨(r.1,0), ?_⟩
    change (r.1 + 0, 0 + r.1) = r
    rw [add_zero, zero_add]
    exact Prod.ext rfl he

private theorem invariantForm {B : Type} [CommRing B] [Algebra K B] (f : Cell →ₗ[K] B) :
    (∀ r, f (act r) = f r) ↔
      (∀ r, f r = aug r • f gen) ∧ (∀ r, f (boundary r) = 0) := by
  constructor
  · intro h
    have hf (r : Cell) : f r = aug r • f gen := by
      calc
        f r = f (r.1 • gen + r.2 • act gen) := congrArg f (decompose r)
        _ = (r.1 + r.2) • f gen := by rw [map_add, map_smul, map_smul, h, add_smul]
        _ = _ := rfl
    refine ⟨hf, fun r => ?_⟩
    have hz : aug (boundary r) = 0 := LinearMap.mem_ker.mp
      (exactAug ▸ (show boundary r ∈ LinearMap.range boundary from ⟨r,rfl⟩))
    rw [hf, hz, zero_smul]
  · rintro ⟨h,_⟩ r
    rw [h (act r), h r]
    exact congrArg (fun a : K => a • f gen) (add_comm r.2 r.1)

private theorem atPoint {B : Type} [CommRing B] (p : B[X]) :
    restrictPoint p = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    unfold restrictPoint at *
    rw [eval_add, coeff_add, hp, hq]
  | monomial n a =>
    cases n <;> simp [restrictPoint, coeff_monomial]

private theorem pointFormula {B : Type} [CommRing B] (p : B[X]) (q k : ℕ) :
    proposedSq p q k = (if k = q then coefficientSq p q k else 0) := by
  by_cases h : k = q
  · subst k
    simp [proposedSq, restrictPoint, coefficientSq]
  by_cases hl : k ≤ q
  · have hn : q-k ≠ 0 := by omega
    simp [proposedSq, restrictPoint, hl, hn, h]
  simp [proposedSq, hl, h]

private theorem component {A B : Type} [AddCommGroup A] [Module K A] [CommRing B] [Algebra K B]
    (F : Family A B) (h : Equivariant F) (x : A) (q i : ℕ) (hi : i ≤ 2*q) :
    (expansion F x q).coeff i = mayD F x i := by
  unfold expansion
  rw [finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · rw [coeff_monomial, if_pos rfl]
    change F i (act gen) (x ⊗ₜ[K] x) = _
    rw [h i gen x x]
    simp [mayD]
  · intro j _ hj
    simp [coeff_monomial, hj]

theorem OMA.solution : type_of% @OMA.S_mo_316116.main := by
  classical
  refine ⟨?_, fun _ _ _ f => invariantForm f, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun a => ⟨(a,0), add_zero a⟩, decompose, ?_, exactAug, ?_⟩
    · intro r
      exact ⟨rfl, rfl, add_comm r.2 r.1⟩
    rw [exactAug]
    ext r
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change r.1 + r.2 = 0 ↔ (r.1 + r.2, r.2 + r.1) = ((0,0) : Cell)
    simp [add_comm r.2 r.1]
  · intro B _ p q k
    refine ⟨?_, atPoint p, ?_, pointFormula p q k, ?_⟩
    · intro ρ hc hx
      unfold restrictPoint
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, eval_add, hp, hq]
      | monomial n a => rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, hc, hx,
          eval_mul, eval_pow, eval_C, eval_X]
    · intro hq x hx
      rw [pointFormula, if_neg (by omega)]
      exact Ne.symm hx
    rw [pointFormula]
    by_cases h : k = q <;> simp [h, eq_comm]
  · intro A B _ _ _ _ F h x q k
    have hc (j : ℕ) : coefficientSq (expansion F x q) q j = maySq F x q j := by
      unfold coefficientSq maySq
      split
      · rw [component F h x q (q-j) (by omega), Int.ofNat_sub (by omega)]
      · simp [mayD, show (q : ℤ) - j < 0 by omega]
    refine ⟨?_, hc k, ?_, ?_⟩
    · intro i r
      have hf := (invariantForm (contract F x i)).mp (fun s => h i s x x)
      refine ⟨?_, hf.2 r⟩
      rw [hf.1 r]
      unfold mayD
      rw [if_neg (by omega), Int.toNat_natCast]
      rfl
    · rw [← hc q]
      simp [coefficientSq, atPoint]
    · intro hl hn
      rw [pointFormula, if_neg (by omega)]
      exact Ne.symm hn
  · refine ⟨⟨fun i => if i = 0 then 1 else 0, ?_, ?_⟩⟩
    · exact (Set.finite_singleton 0).subset (by
        intro i hi
        by_contra hn
        have h : i ≠ 0 := hn
        exact hi (if_neg h))
    · rw [tsum_eq_single 0]
      · simp
      · intro i hi
        simp [hi]
  · intro x
    apply Subtype.ext
    funext i
    exact neg_neg (x.val i)
  intro X inst ne q b
  let w : W := fun y => if y = b then 1 else 0
  let u : Co X q := fun _ => 1
  let s : C(Δ (q+q), X) := ContinuousMap.const _ (Classical.choice ne)
  have bad : theta b (w ∘ antipode) u u ≠ theta b w u u := by
    intro h
    have hs : w (antipode b) * 1 * 1 = w b * 1 * 1 := congrFun h s
    simp [w, moved b] at hs
  refine ⟨fun _ _ _ _ => rfl, ?_, fun h => bad (h w u u), ?_⟩
  · intro F
    constructor
    · intro h
      have hk : relations X q ≤ LinearMap.ker F := by
        apply Submodule.span_le.mpr
        rintro z ⟨v, a, c, rfl⟩
        change F (pureInput (v ∘ antipode) a c - pureInput v c a) = 0
        rw [map_sub, h v c a, sub_self]
      exact ⟨(relations X q).liftQ F hk, fun _ => rfl⟩
    · rintro ⟨T, ht⟩ v a c
      rw [← ht, ← ht]
      exact congrArg T (swapInput v c a)
  rintro ⟨T, hT⟩
  apply bad
  rw [← hT, ← hT]
  exact congrArg T (swapInput w u u)
