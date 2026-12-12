import OMAStatements.S_mo_275144

open OMA.S_mo_275144
open Filter Set

noncomputable section

namespace MO275144

def q0 (i : ℕ) : ℤ := (i : ℤ)^2 + (i : ℤ)

def q1 (i : ℕ) : Finset (ℤ × ℕ) :=
  (Encodable.decode (Nat.unpair i).2).getD ∅

theorem q2 {i j : ℕ} {n : ℤ}
    (hi₁ : -(i : ℤ) ≤ n - q0 i) (hi₂ : n - q0 i ≤ (i : ℤ))
    (hj₁ : -(j : ℤ) ≤ n - q0 j) (hj₂ : n - q0 j ≤ (j : ℤ)) :
    i = j := by
  have aux (a b : ℕ) (hab : a < b) :
      q0 a + (a : ℤ) < q0 b - (b : ℤ) := by
    have h₁ : (a : ℤ) + 1 ≤ (b : ℤ) := by omega
    have h₂ : 0 ≤ (a : ℤ) + 1 := by positivity
    have h₃ : ( (a : ℤ) + 1) * ((a : ℤ) + 1) ≤ (b : ℤ) * (b : ℤ) :=
      mul_le_mul h₁ h₁ h₂ (by positivity)
    unfold q0
    nlinarith
  rcases lt_trichotomy i j with hij | hij | hij
  · have := aux i j hij
    omega
  · exact hij
  · have := aux j i hij
    omega

def q3 (k : ℕ) (n : ℤ) : ℂ := by
  classical
  exact if ∃ i : ℕ, -(i : ℤ) ≤ n - q0 i ∧ n - q0 i ≤ (i : ℤ) ∧
      (n - q0 i, k) ∈ q1 i then 1 else 0

theorem q4 (k : ℕ) (n : ℤ) : q3 k n = 0 ∨ q3 k n = 1 := by
  unfold q3
  split <;> simp

def q5 (k : ℕ) : BoundedSequences :=
  BoundedContinuousFunction.mkOfBound ⟨q3 k, continuous_of_discreteTopology⟩ 2
    (by
      intro x y
      change dist (q3 k x) (q3 k y) ≤ 2
      rcases q4 k x with hx | hx <;>
        rcases q4 k y with hy | hy <;>
          rw [hx, hy, dist_eq_norm] <;> simp)

theorem q6 (k : ℕ) (n : ℤ) : q5 k n = 0 ∨ q5 k n = 1 :=
  q4 k n

theorem q7 (target : ℕ → ℤ → ℂ) (h : ∀ k n, target k n = 0 ∨ target k n = 1)
    (N : ℕ) : ∃ t : ℤ, ∀ k n, k ≤ N → -(N : ℤ) ≤ n → n ≤ (N : ℤ) →
      q5 k (n + t) = target k n := by
  classical
  let s : Finset (ℤ × ℕ) :=
    ((Finset.Icc (-(N : ℤ)) (N : ℤ)).product (Finset.range (N + 1))).filter
      (fun p => target p.2 p.1 = 1)
  let i := Nat.pair N (Encodable.encode s)
  have hi : N ≤ i := Nat.left_le_pair _ _
  have hs : q1 i = s := by
    simp [q1, i, Nat.unpair_pair, Encodable.encodek]
  refine ⟨q0 i, fun k n hk hn₁ hn₂ => ?_⟩
  have ha : -(i : ℤ) ≤ n + q0 i - q0 i := by omega
  have hb : n + q0 i - q0 i ≤ (i : ℤ) := by omega
  have hc : n + q0 i - q0 i = n := by omega
  change q3 k (n + q0 i) = target k n
  unfold q3
  rcases h k n with h0 | h1
  · rw [h0]
    apply if_neg
    rintro ⟨j, hj₁, hj₂, hj⟩
    have hji := q2 ha hb hj₁ hj₂
    subst j
    rw [hc, hs] at hj
    have := (Finset.mem_filter.mp hj).2
    change target k n = 1 at this
    rw [h0] at this
    exact zero_ne_one this
  · rw [h1]
    apply if_pos
    refine ⟨i, ha, hb, ?_⟩
    rw [hc, hs]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hn₁, hn₂⟩,
        Finset.mem_range.mpr (by omega)⟩, h1⟩

theorem q8 : q5 0 ≠ 0 := by
  obtain ⟨t, ht⟩ := q7 (fun _ _ => 1) (fun _ _ => Or.inr rfl) 0
  have ht' : q5 0 t = 1 := by simpa using ht 0 0 (by omega) (by omega) (by omega)
  intro h
  rw [h] at ht'
  exact zero_ne_one ht'

abbrev q9 := shiftCommutant

def q10 : Ultrafilter ℕ := Ultrafilter.of atTop

theorem q11 (t : ℕ → ℤ) (x : BoundedSequences) (n : ℤ) :
    ∃ z : ℂ, ‖z‖ ≤ ‖x‖ ∧ Tendsto (fun m => x (n + t m)) (q10 : Filter ℕ) (nhds z) := by
  let f : ℕ → ℂ := fun m => x (n + t m)
  have h : (Ultrafilter.map f q10 : Filter ℂ) ≤ 𝓟 (Metric.closedBall 0 ‖x‖) := by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff]
    change f ⁻¹' Metric.closedBall 0 ‖x‖ ∈ (q10 : Filter ℕ)
    exact Filter.Eventually.of_forall (fun m => by
      simpa [f, Metric.mem_closedBall, dist_zero_right] using
        BoundedContinuousFunction.norm_coe_le_norm x (n + t m))
  obtain ⟨z, hz, hlim⟩ :=
    (isCompact_closedBall (0 : ℂ) ‖x‖).ultrafilter_le_nhds (Ultrafilter.map f q10) h
  refine ⟨z, ?_, ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hz
  · change Filter.map f (q10 : Filter ℕ) ≤ nhds z
    rw [← Ultrafilter.coe_map]
    exact hlim

def q12 (t : ℕ → ℤ) (x : BoundedSequences) (n : ℤ) : ℂ :=
  Classical.choose (q11 t x n)

theorem q13 (t : ℕ → ℤ) (x : BoundedSequences) (n : ℤ) :
    ‖q12 t x n‖ ≤ ‖x‖ :=
  (Classical.choose_spec (q11 t x n)).1

theorem q14 (t : ℕ → ℤ) (x : BoundedSequences) (n : ℤ) :
    Tendsto (fun m => x (n + t m)) (q10 : Filter ℕ) (nhds (q12 t x n)) :=
  (Classical.choose_spec (q11 t x n)).2

def q15 (t : ℕ → ℤ) (x : BoundedSequences) : BoundedSequences :=
  BoundedContinuousFunction.mkOfBound ⟨q12 t x, continuous_of_discreteTopology⟩
    (2 * ‖x‖) (by
      intro a b
      change dist (q12 t x a) (q12 t x b) ≤ 2 * ‖x‖
      rw [dist_eq_norm]
      calc
        ‖q12 t x a - q12 t x b‖ ≤ ‖q12 t x a‖ + ‖q12 t x b‖ := norm_sub_le _ _
        _ ≤ 2 * ‖x‖ := by linarith [q13 t x a, q13 t x b])

def q16 (t : ℕ → ℤ) : BoundedSequences →L[ℂ] BoundedSequences :=
  LinearMap.mkContinuous
    { toFun := q15 t
      map_add' := by
        intro x y
        ext1 n
        change q12 t (x + y) n = q12 t x n + q12 t y n
        apply tendsto_nhds_unique (q14 t (x + y) n)
        exact (q14 t x n).add (q14 t y n)
      map_smul' := by
        intro c x
        ext1 n
        change q12 t (c • x) n = c • q12 t x n
        apply tendsto_nhds_unique (q14 t (c • x) n)
        exact (q14 t x n).const_smul c }
    1 (by
      intro x
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr (q13 t x))

def q17 (t : ℕ → ℤ) : q9 :=
  ⟨q16 t, by
    apply (Subalgebra.mem_centralizer_iff ℂ).mpr
    intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    ext1 x
    ext1 n
    change q12 t x (n - 1) = q12 t (bilateralShift x) n
    apply tendsto_nhds_unique (q14 t x (n - 1))
    apply (q14 t (bilateralShift x) n).congr'
    exact Filter.Eventually.of_forall fun m => by
      change x ((n + t m) - 1) = x ((n - 1) + t m)
      congr 1; omega⟩

theorem q18 (target : ℕ → ℤ → ℂ)
    (h : ∀ k n, target k n = 0 ∨ target k n = 1) :
    ∃ a : q9, ∀ k n, (a : BoundedSequences →L[ℂ] BoundedSequences) (q5 k) n =
      target k n := by
  choose t ht using q7 target h
  refine ⟨q17 t, fun k n => ?_⟩
  change q12 t (q5 k) n = target k n
  apply tendsto_nhds_unique (q14 t (q5 k) n)
  have he : ∀ᶠ m : ℕ in atTop, target k n = q5 k (n + t m) := by
    filter_upwards [eventually_ge_atTop (k + n.natAbs)] with m hm
    exact (ht m k n (by omega) (by omega) (by omega)).symm
  have hc : Tendsto (fun _ : ℕ => target k n) (q10 : Filter ℕ) (nhds (target k n)) :=
    tendsto_const_nhds
  exact hc.congr' (he.filter_mono (Ultrafilter.of_le atTop))

section

variable {A : Type} [NormedRing A]

theorem q19 [CompleteSpace A] {M : Ideal A} (hM : M.IsMaximal) : IsClosed (M : Set A) := by
  have hproper : (M.topologicalClosure : Ideal A) ≠ ⊤ := by
    intro ht
    have h1 : (1 : A) ∈ closure (M : Set A) := by
      change (1 : A) ∈ M.topologicalClosure
      rw [ht]
      exact Submodule.mem_top
    obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.mp h1 1 zero_lt_one
    have hn : ‖1 - b‖ < 1 := by exact (dist_eq_norm (1 : A) b) ▸ hd
    have hu := isUnit_one_sub_of_norm_lt_one hn
    rw [sub_sub_cancel (1 : A) b] at hu
    exact hM.ne_top (M.eq_top_of_isUnit_mem hb hu)
  rw [hM.eq_of_le hproper M.le_topologicalClosure]
  exact M.isClosed_topologicalClosure

instance quotientBoundedSMul (M : Submodule A A) : IsBoundedSMul A (A ⧸ M) := by
  apply IsBoundedSMul.of_norm_smul_le
  intro a x
  by_cases ha : a = 0
  · simp [ha]
  have haz : 0 < ‖a‖ := norm_pos_iff.mpr ha
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨m, hm, hmn⟩ := Submodule.Quotient.norm_mk_lt x (div_pos hε haz)
  have he : ‖a‖ * (ε / ‖a‖) = ε := by field_simp
  calc
    ‖a • x‖ = ‖(Submodule.Quotient.mk (a • m) : A ⧸ M)‖ := by
      rw [Submodule.Quotient.mk_smul M, hm]
    _ ≤ ‖a * m‖ := Submodule.Quotient.norm_mk_le M _
    _ ≤ ‖a‖ * ‖m‖ := norm_mul_le _ _
    _ ≤ ‖a‖ * (‖x‖ + ε / ‖a‖) := mul_le_mul_of_nonneg_left hmn.le (norm_nonneg _)
    _ = ‖a‖ * ‖x‖ + ε := by rw [mul_add, he]

variable [NormedAlgebra ℂ A]

def q20 (M : Submodule A A) :
    A →ₐ[ℂ] ((A ⧸ M) →L[ℂ] (A ⧸ M)) where
  toFun := ContinuousLinearMap.lsmul ℂ A
  map_one' := by
    ext x
    exact one_smul A x
  map_zero' := by
    ext x
    exact zero_smul A x
  map_mul' := by
    intro a b
    ext x
    exact mul_smul a b x
  map_add' := by
    intro a b
    ext x
    exact add_smul a b x
  commutes' := by
    intro c
    ext x
    change (algebraMap ℂ A c) • x = c • x
    rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]

theorem q21 (M : Submodule A A) (a : A) (x : A ⧸ M) :
    q20 M a x = a • x := rfl

theorem q22 (M : Submodule A A) :
    Continuous (q20 M) := (ContinuousLinearMap.lsmul ℂ A).continuous

theorem q23 (M : Ideal A) (hM : M.IsMaximal)
    (V : Submodule ℂ (A ⧸ M))
    (hV : ∀ (a : A) (x : A ⧸ M), x ∈ V →
      q20 M a x ∈ V) : V = ⊥ ∨ V = ⊤ := by
  let S : Submodule A A := M
  let X := A ⧸ S
  let J : Ideal A :=
    { carrier := {a | (Submodule.Quotient.mk a : X) ∈ V}
      zero_mem' := by
        change (Submodule.Quotient.mk 0 : X) ∈ V
        rw [Submodule.Quotient.mk_zero S]
        exact V.zero_mem
      add_mem' := by
        intro a b ha hb
        change (Submodule.Quotient.mk (a + b) : X) ∈ V
        rw [Submodule.Quotient.mk_add S]
        exact V.add_mem ha hb
      smul_mem' := by
        intro a b hb
        change (Submodule.Quotient.mk (a • b) : X) ∈ V
        rw [Submodule.Quotient.mk_smul S]
        exact hV a _ hb }
  have hMJ : M ≤ J := by
    intro a ha
    change (Submodule.Quotient.mk a : X) ∈ V
    rw [(Submodule.Quotient.mk_eq_zero S).mpr ha]
    exact V.zero_mem
  rcases hM.out.le_iff.mp hMJ with htop | hEq
  · right
    apply top_unique
    intro x _
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective S x
    change a ∈ J
    rw [htop]
    exact Submodule.mem_top
  · left
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective S x
    change (Submodule.Quotient.mk a : X) = 0
    apply (Submodule.Quotient.mk_eq_zero S).mpr
    change a ∈ M
    rw [← hEq]
    exact hx

theorem q24 [CompleteSpace A] (J : Ideal A) (hJ : J ≠ ⊤) (p q : ℕ → A)
    (hdiag : ∀ i, q i * p i - 1 ∈ J)
    (hoff : ∀ j i, i ≠ j → q j * p i ∈ J) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X),
      ¬ FiniteDimensional ℂ X ∧
        ∃ π : A →ₐ[ℂ] (X →L[ℂ] X), Continuous π ∧
          ∀ V : Submodule ℂ X,
            (∀ (a : A) (x : X), x ∈ V → π a x ∈ V) → V = ⊥ ∨ V = ⊤ := by
  obtain ⟨M, hM, hJM⟩ := J.exists_le_maximal hJ
  let S : Submodule A A := M
  let : IsClosed (S : Set A) := q19 hM
  let X := A ⧸ S
  let u : X := Submodule.Quotient.mk (1 : A)
  have hu : u ≠ 0 := by
    intro h
    exact ((Ideal.ne_top_iff_one M).mp hM.ne_top) ((Submodule.Quotient.mk_eq_zero S).mp h)
  let v (i : ℕ) : X := Submodule.Quotient.mk (p i)
  have heval (j i : ℕ) : q20 S (q j) (v i) = if i = j then u else 0 := by
    rw [q21]
    change q j • (Submodule.Quotient.mk (p i) : X) = _
    rw [← Submodule.Quotient.mk_smul S]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      exact (Submodule.Quotient.eq S).mpr (hJM (hdiag i))
    · rw [if_neg hij]
      exact (Submodule.Quotient.mk_eq_zero S).mpr (hJM (hoff j i hij))
  have hv : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro s g hs j hj
    have hsum : ∑ i ∈ s, g i • (q20 S (q j) (v i)) = 0 := by
      simpa only [map_sum, map_smul, map_zero] using
        congrArg (fun x => q20 S (q j) x) hs
    rw [Finset.sum_eq_single j] at hsum
    · rw [heval, if_pos rfl] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hu
    · intro i _ hij
      rw [heval, if_neg hij, smul_zero]
    · intro hn
      exact (hn hj).elim
  refine ⟨X, inferInstance, inferInstance, inferInstance, ?_, q20 S,
    q22 S, ?_⟩
  · intro h
    let : FiniteDimensional ℂ X := h
    exact @not_finite ℕ inferInstance hv.finite
  · exact q23 M hM

end
abbrev q25 := BoundedSequences →L[ℂ] BoundedSequences

instance commutantComplete : CompleteSpace ↥q9 := by
  let : IsClosed (shiftCommutant : Set q25) := Set.isClosed_centralizer _
  exact IsClosed.completeSpace_coe

def q26 (v : BoundedSequences) : Ideal q9 where
  carrier := {a | (a : q25) v = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change (a : q25) v = 0 at ha
    change (b : q25) v = 0 at hb
    change (a : q25) v + (b : q25) v = 0
    rw [ha, hb, add_zero]
  smul_mem' a b hb := by
    change (b : q25) v = 0 at hb
    change (a : q25) ((b : q25) v) = 0
    rw [hb, map_zero]

theorem q27 (flag : Bool) : hasIrreducibleRepresentation flag := by
  classical
  have hexP (k : ℕ) : ∃ a : q9, (a : q25) (q5 0) = q5 k := by
    obtain ⟨a, ha⟩ := q18 (fun _ n => q5 k n) (fun _ n => q6 k n)
    exact ⟨a, BoundedContinuousFunction.ext (ha 0)⟩
  have hexQ (j : ℕ) : ∃ a : q9, ∀ i : ℕ,
      (a : q25) (q5 i) = if i = j then q5 0 else 0 := by
    obtain ⟨a, ha⟩ := q18 (fun i n => if i = j then q5 0 n else 0)
      (by
        intro i n
        by_cases hij : i = j
        · simpa only [if_pos hij] using q6 0 n
        · exact Or.inl (if_neg hij))
    refine ⟨a, fun i => ?_⟩
    ext1 n
    by_cases hij : i = j <;> simpa [hij] using ha i n
  choose p hp using hexP
  choose q hq using hexQ
  let J := q26 (q5 0)
  have hJ : J ≠ ⊤ := by
    intro ht
    have h1 : (1 : q9) ∈ J := (Ideal.eq_top_iff_one (I := J)).mp ht
    exact q8 h1
  have hdiag (i : ℕ) : q i * p i - 1 ∈ J := by
    change (q i : q25) ((p i : q25) (q5 0)) - q5 0 = 0
    rw [hp i, hq i i, if_pos rfl, sub_self]
  have hoff (j i : ℕ) (hij : i ≠ j) : q j * p i ∈ J := by
    change (q j : q25) ((p i : q25) (q5 0)) = 0
    rw [hp i, hq j i, if_neg hij]
  obtain ⟨X, hX, hnorm, hcomplete, hdim, π, hcont, hirr⟩ :=
    q24 J hJ p q hdiag hoff
  exact ⟨X, hX, hnorm, hcomplete, hdim, π, hcont, fun V _ hV => hirr V hV⟩

end MO275144

theorem OMA.solution : type_of% @OMA.S_mo_275144.main :=
  ⟨MO275144.q27 false, MO275144.q27 true⟩
