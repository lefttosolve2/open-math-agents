import OMAStatements.S_mo_466499

/-!
# An arithmetic test for homogeneous harmonic self-maps of spheres

First treat an arbitrary system of integral quadratic forms in projective
coordinates. Normalizing at a largest coordinate makes the search compact.
Rounding at scale k changes a product by at most 2k. In the other direction,
a convergent subsequence of normalized grid points gives an exact common zero.

For the spherical equations the extra scale coordinate cannot vanish at a
nonzero solution. This follows from the sum of squares identity over the
reals and uniqueness of polynomial coefficients.
-/

noncomputable section

open OMA.S_mo_466499
open Finset Filter Topology

namespace OMA.MO466499

section Grid

variable {I J : Type} [Fintype I]

def form (M : I → I → ℤ) (x : I → ℝ) : ℝ :=
  ∑ a, ∑ b, (M a b : ℝ) * (x a * x b)

def weight (M : I → I → ℤ) : ℝ :=
  ∑ a, ∑ b, |(M a b : ℝ)|

lemma scaleForm (M : I → I → ℤ) (x : I → ℝ) (c : ℝ) :
    form M (fun a => c * x a) = c ^ 2 * form M x := by
  simp only [form, Finset.mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

lemma formBound (M : I → I → ℤ) (x y : I → ℝ) (K : ℝ)
    (hx : ∀ a, |x a| ≤ K) (hy : ∀ a, |y a| ≤ K)
    (hxy : ∀ a, |x a - y a| ≤ 1) :
    |form M x - form M y| ≤ 2 * K * weight M := by
  have hk : ∀ a b, |x a * x b - y a * y b| ≤ 2 * K := by
    intro a b
    have h1 := mul_le_mul (hxy a) (hx b) (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul (hy a) (hxy b) (abs_nonneg _) ((abs_nonneg _).trans (hy a))
    rw [show x a * x b - y a * y b = (x a - y a) * x b + y a * (x b - y b) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    linarith
  unfold form weight
  rw [← sum_sub_distrib, Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun a _ => ?_
  rw [← sum_sub_distrib, Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun b _ => ?_
  rw [← mul_sub, abs_mul, mul_comm (2 * K)]
  exact mul_le_mul_of_nonneg_left (hk a b) (abs_nonneg _)

lemma passOfSolution [Nonempty I] (M : J → I → I → ℤ) (x : I → ℝ)
    (hne : x ≠ 0) (hs : ∀ r, form (M r) x = 0) (k : ℕ) (hk : 0 < k) :
    Pass M k := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun a => |x a|) univ_nonempty
  have hi0 : x i ≠ 0 := by
    intro h
    apply hne
    funext a
    have := hi a (mem_univ _)
    simpa [h] using this
  let y := fun a => ((k : ℝ) / x i) * x a
  have hy (a) : |y a| ≤ k := by
    change |(k : ℝ) / x i * x a| ≤ k
    rw [abs_mul, abs_div, Nat.abs_cast]
    calc
      _ ≤ (k : ℝ) / |x i| * |x i| :=
        mul_le_mul_of_nonneg_left (hi a (mem_univ _)) (by positivity)
      _ = _ := div_mul_cancel₀ _ (abs_ne_zero.mpr hi0)
  let z : I → ℤ := fun a => ⌊y a⌋
  have hz (a) : |z a| ≤ (k : ℤ) := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hy a)
    apply abs_le.mpr
    constructor
    · exact Int.le_floor.mpr (by push_cast; exact hl)
    · exact_mod_cast (Int.floor_le (y a)).trans hu
  refine ⟨z, hz, ⟨i, ?_⟩, fun r => ?_⟩
  · have yi : y i = (k : ℝ) := div_mul_cancel₀ _ hi0
    simp [z, yi]
  · have h0 : form (M r) y = 0 := by
      unfold y
      rw [scaleForm, hs, mul_zero]
    have hdiff (a) : |(z a : ℝ) - y a| ≤ 1 := by
      unfold z
      exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (y a)],
        by linarith [Int.floor_le (y a)]⟩
    have h := formBound (M r) (fun a => (z a : ℝ)) y k
      (fun a => by exact_mod_cast hz a) hy hdiff
    rw [h0, sub_zero] at h
    unfold form weight at h
    apply (Int.cast_le (R := ℝ)).mp
    push_cast
    exact h

lemma normalized (M : J → I → I → ℤ) (k : ℕ) (hk : 0 < k) (h : Pass M k) :
    ∃ y : I → ℝ, (∀ a, |y a| ≤ 1) ∧ (∃ i, y i = 1) ∧
      ∀ r, |form (M r) y| ≤ (2 * weight (M r)) / k := by
  obtain ⟨z, hz, ⟨i, hi⟩, hb⟩ := h
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨fun a => (k : ℝ)⁻¹ * (z a : ℝ), fun a => ?_, ⟨i, ?_⟩, fun r => ?_⟩
  · rw [abs_mul, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ hk', mul_one]
    exact_mod_cast hz a
  · change (k : ℝ)⁻¹ * (z i : ℝ) = 1
    rw [hi, Int.cast_natCast, inv_mul_cancel₀ hk'.ne']
  · have ht : |form (M r) (fun a => (z a : ℝ))| ≤ 2 * (k : ℝ) * weight (M r) := by
      unfold form weight
      have hu := (Int.cast_le (R := ℝ)).mpr (hb r)
      push_cast at hu
      exact hu
    rw [scaleForm, abs_mul, abs_of_nonneg (sq_nonneg _)]
    apply (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans
    exact le_of_eq (by field_simp)

theorem grid [Nonempty I] (M : J → I → I → ℤ) :
    (∃ x : I → ℝ, x ≠ 0 ∧ ∀ r, form (M r) x = 0) ↔ ∀ k : ℕ, 0 < k → Pass M k := by
  constructor
  · rintro ⟨x, h, hs⟩
    exact passOfSolution M x h hs
  intro h
  choose y hb hu he using fun k : ℕ => normalized M (k+1) (by omega) (h (k+1) (by omega))
  have hb' (k) : y k ∈ Set.Icc (-1 : I → ℝ) 1 :=
    ⟨fun i => (abs_le.mp (hb k i)).1, fun i => (abs_le.mp (hb k i)).2⟩
  obtain ⟨x, _, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hb'
  refine ⟨x, ?_, fun r => ?_⟩
  · have hc : IsClosed (⋃ a : I, {t : I → ℝ | t a = 1}) :=
      isClosed_iUnion_of_finite fun a => isClosed_eq (continuous_apply a) continuous_const
    have hx := hc.mem_of_tendsto hlim (Eventually.of_forall fun k =>
      Set.mem_iUnion.mpr (hu (φ k)))
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
    intro hzero
    change x a = 1 at ha
    simp [hzero] at ha
  · have cont : Continuous (fun t : I → ℝ => |form (M r) t|) := by
      unfold form
      fun_prop
    have hseq : Tendsto (fun k : ℕ => ((φ k + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
    have hbound : Tendsto (fun k => (2 * weight (M r)) / ((φ k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hseq
    have hx : |form (M r) x| ≤ 0 := le_of_tendsto_of_tendsto
      ((cont.tendsto x).comp hlim) hbound (Eventually.of_forall fun k => he (φ k) r)
    exact abs_nonpos_iff.mp hx

end Grid

open MvPolynomial

variable {n l : ℕ}

abbrev liftPoly {n : ℕ} := MvPolynomial.map (σ := Fin n) (Int.castRingHom ℝ)

/-- Reconstruct coordinate i from the entries of x. -/
def build (x : Index n l → ℝ) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  ∑ a, C (x a) * liftPoly (col i a)

lemma memPowers {d : Fin n →₀ ℕ} : d ∈ powers n l ↔ d.degree = l := by
  rw [powers, mem_finsuppAntidiag', Finsupp.degree_apply]
  simp [Finsupp.sum]

lemma build_eq (x : Index n l → ℝ) (i : Fin n) :
    build x i = ∑ d : ↥(powers n l), monomial d.val (x (some (i, d))) := by
  rw [build, Fintype.sum_option, Fintype.sum_prod_type]
  simp [col, liftPoly, apply_ite, map_monomial, C_mul_monomial]

lemma build_hom (x : Index n l → ℝ) (i : Fin n) : (build x i).IsHomogeneous l := by
  rw [build_eq]
  exact IsHomogeneous.sum _ _ _ fun d _ => isHomogeneous_monomial _ (memPowers.mp d.property)

lemma build_coeff (x : Index n l → ℝ) (i : Fin n) (d : ↥(powers n l)) :
    coeff d.val (build x i) = x (some (i, d)) := by
  rw [build_eq, coeff_sum, Finset.sum_eq_single d]
  · simp [coeff_monomial]
  · intro e _ h
    simp [coeff_monomial, show e.val ≠ d.val from fun h' => h (Subtype.ext h')]
  · simp

lemma build_from (P : Fin n → MvPolynomial (Fin n) ℝ)
    (hP : ∀ i, (P i).IsHomogeneous l) :
    ∃ x : Index n l → ℝ, x none = 1 ∧ build x = P := by
  let x : Index n l → ℝ
    | none => 1
    | some (i,d) => coeff d.val (P i)
  refine ⟨x, rfl, ?_⟩
  funext i
  rw [build_eq]
  have hsub : (P i).support ⊆ powers n l := by
    intro d hd
    exact memPowers.mpr (by
      by_contra h
      exact mem_support_iff.mp hd ((hP i).coeff_eq_zero h))
  calc
    _ = ∑ d ∈ powers n l, monomial d (coeff d (P i)) :=
      Finset.sum_attach (powers n l) (fun d => monomial d (coeff d (P i)))
    _ = _ := by
      apply Eq.trans _ (MvPolynomial.as_sum (P i)).symm
      symm
      apply Finset.sum_subset hsub
      intro d _ h
      simp [notMem_support_iff.mp h]

/-- Contract the polynomial matrix with a real vector on both sides. -/
def contract (x : Index n l → ℝ) (r : Option (Fin n)) : MvPolynomial (Fin n) ℝ :=
  ∑ a, ∑ b, C (x a * x b) * liftPoly (entry n l r a b)

lemma coeff_contract (x : Index n l → ℝ) (r : Option (Fin n)) (d : Fin n →₀ ℕ) :
    coeff d (contract x r) = form (fun a b => coeff d (entry n l r a b)) x := by
  simp only [contract, form, coeff_sum, coeff_C_mul, liftPoly, coeff_map, Int.coe_castRingHom]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_comm _ _

lemma rows (x : Index n l → ℝ) :
    (∀ r, form (table n l r) x = 0) ↔ ∀ r, contract x r = 0 := by
  constructor
  · intro h r
    ext d
    rw [coeff_zero, coeff_contract]
    by_cases hd : d ∈ exps n l r
    · exact h ⟨r, d, hd⟩
    · have h0 (a b : Index n l) : coeff d (entry n l r a b) = 0 := by
        by_contra hne
        exact hd (mem_biUnion.mpr ⟨a, mem_univ _, mem_biUnion.mpr
          ⟨b, mem_univ _, mem_support_iff.mpr hne⟩⟩)
      simp [form, h0]
  · rintro h ⟨r, d, _⟩
    change form (fun a b => coeff d (entry n l r a b)) x = 0
    rw [← coeff_contract, h, coeff_zero]

lemma lap_C (c : ℝ) (P : MvPolynomial (Fin n) ℝ) : lap (C c * P) = C c * lap P := by
  simp only [lap, pderiv_C_mul, Finset.mul_sum]

lemma lap_build (x : Index n l → ℝ) (i : Fin n) :
    lap (build x i) = ∑ a, C (x a) * liftPoly (lap (col i a)) := by
  simp only [lap, build, map_sum, liftPoly, pderiv_C_mul, pderiv_map, Finset.mul_sum]
  exact Finset.sum_comm

lemma lapRow (x : Index n l → ℝ) (i : Fin n) :
    contract x (some i) = C (x none) * lap (build x i) := by
  rw [contract, Fintype.sum_option, lap_build, Finset.mul_sum]
  simp only [entry, if_true, Option.some_ne_none, if_false, map_zero, mul_zero,
    sum_const_zero, add_zero, map_mul, mul_assoc]

lemma scaleRow (x : Index n l → ℝ) :
    (∑ a, ∑ b, C (x a * x b) * liftPoly
      (if a = none ∧ b = none then radius n ℤ ^ l else 0)) =
        C (x none ^ 2) * radius n ℝ ^ l := by
  rw [Fintype.sum_option]
  simp [liftPoly, apply_ite, radius, sq]

lemma normRow (x : Index n l → ℝ) :
    contract x none = (∑ i, build x i ^ 2) - C (x none ^ 2) * radius n ℝ ^ l := by
  simp only [contract, entry, map_sub, mul_sub, Finset.sum_sub_distrib]
  rw [scaleRow]
  congr 1
  simp only [map_sum, map_mul, build, sq]
  rw [show (∑ i, (∑ a, C (x a) * liftPoly (col i a)) *
      (∑ b, C (x b) * liftPoly (col i b))) =
      ∑ i, ∑ a, ∑ b, (C (x a) * liftPoly (col i a)) *
        (C (x b) * liftPoly (col i b)) by
        simp only [Finset.sum_mul_sum]]
  simp only [Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by ring

/-- A vanishing scale would force every coordinate to vanish at every real point. -/
lemma scale_ne_zero (x : Index n l → ℝ) (hx : x ≠ 0) (h : contract x none = 0) :
    x none ≠ 0 := by
  intro h0
  rw [normRow, h0] at h
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), map_zero, zero_mul, sub_zero] at h
  have hp (i : Fin n) : build x i = 0 := by
    apply MvPolynomial.funext
    intro v
    have he := congrArg (eval v) h
    simp only [map_sum, map_pow, map_zero] at he
    have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (eval v (build x j)))).mp
      he i (mem_univ i)
    rw [map_zero]
    exact sq_eq_zero_iff.mp hz
  apply hx
  funext a
  rcases a with _ | ⟨i,d⟩
  · exact h0
  · rw [← build_coeff x i d, hp, coeff_zero]
    rfl

lemma fromMap (m l : ℕ) (h : Occurs m l) :
    ∃ x : Index (m+1) l → ℝ, x ≠ 0 ∧ ∀ r, form (table (m+1) l r) x = 0 := by
  obtain ⟨P, hP, hn⟩ := h
  obtain ⟨x, h1, he⟩ := build_from P (fun i => (hP i).1)
  refine ⟨x, fun h0 => by simp [h0] at h1, (rows x).mpr ?_⟩
  rintro (_ | i)
  · rw [normRow, he, hn, h1, one_pow, map_one, one_mul, sub_self]
  · rw [lapRow, he, (hP i).2, mul_zero]

lemma toMap (m l : ℕ) (x : Index (m+1) l → ℝ) (hx : x ≠ 0)
    (hs : ∀ r, form (table (m+1) l r) x = 0) : Occurs m l := by
  have h := (rows x).mp hs
  have hn := h none
  have hne := scale_ne_zero x hx hn
  rw [normRow, sub_eq_zero] at hn
  refine ⟨fun i => C (x none)⁻¹ * build x i, fun i => ⟨(build_hom x i).C_mul _, ?_⟩, ?_⟩
  · have hi := h (some i)
    rw [lapRow] at hi
    have hconst : C (x none) ≠ (0 : MvPolynomial (Fin (m+1)) ℝ) := by
      simpa using hne
    rw [lap_C, (mul_eq_zero.mp hi).resolve_left hconst, mul_zero]
  · simp only [mul_pow, ← Finset.mul_sum, hn]
    rw [← mul_assoc, ← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hne, one_pow,
      map_one, one_mul]

/-- The dot and cross products of two triples give the four mixed coordinates.
The squared length difference is harmonic since the two triples have equal size. -/
def exampleMap : Fin 6 → MvPolynomial (Fin 6) ℝ :=
  ![X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - (X 3 ^ 2 + X 4 ^ 2 + X 5 ^ 2),
    C 2 * (X 0 * X 3 + X 1 * X 4 + X 2 * X 5),
    C 2 * (X 1 * X 5 - X 2 * X 4),
    C 2 * (X 2 * X 3 - X 0 * X 5),
    C 2 * (X 0 * X 4 - X 1 * X 3),
    0]

lemma hm (i j : Fin 6) : IsHomogeneous (X i * X j : MvPolynomial (Fin 6) ℝ) 2 :=
  (isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ j)

lemma exampleHom (i : Fin 6) : (exampleMap i).IsHomogeneous 2 := by
  fin_cases i
  · exact (((isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 1 2)).add
      (isHomogeneous_X_pow 2 2)).sub (((isHomogeneous_X_pow 3 2).add
        (isHomogeneous_X_pow 4 2)).add (isHomogeneous_X_pow 5 2))
  · exact (((hm 0 3).add (hm 1 4)).add (hm 2 5)).C_mul 2
  · exact ((hm 1 5).sub (hm 2 4)).C_mul 2
  · exact ((hm 2 3).sub (hm 0 5)).C_mul 2
  · exact ((hm 0 4).sub (hm 1 3)).C_mul 2
  · exact isHomogeneous_zero (Fin 6) ℝ 2

lemma lap_add (p q : MvPolynomial (Fin 6) ℝ) : lap (p + q) = lap p + lap q := by
  simp only [lap, map_add, sum_add_distrib]

lemma lap_sub (p q : MvPolynomial (Fin 6) ℝ) : lap (p - q) = lap p - lap q := by
  simp only [lap, map_sub, sum_sub_distrib]

lemma lapProd (i j : Fin 6) :
    lap (X i * X j : MvPolynomial (Fin 6) ℝ) = if i = j then 2 else 0 := by
  unfold lap
  by_cases hij : i = j
  · subst j
    rw [Finset.sum_eq_single i]
    · simp [one_add_one_eq_two]
    · intro b _ hb
      simp [hb.symm]
    · simp
  · rw [if_neg hij]
    apply sum_eq_zero
    intro b _
    by_cases hi : i = b
    · subst b
      simp [Ne.symm hij]
    by_cases hj : j = b
    · subst b
      simp [hij]
    simp [hi, hj]

set_option maxHeartbeats 800000 in
lemma exampleLap (i : Fin 6) : lap (exampleMap i) = 0 := by
  fin_cases i <;> norm_num [exampleMap, sq, lap_add, lap_sub, lap_C, lapProd, Fin.ext_iff]
  simp [lap]

set_option maxHeartbeats 800000 in
lemma exampleNorm : ∑ i, (exampleMap i) ^ 2 = radius 6 ℝ ^ 2 := by
  have two : (C (2 : ℝ) : MvPolynomial (Fin 6) ℝ) = 2 := map_ofNat _ 2
  simp [exampleMap, radius, Fin.sum_univ_succ, two]
  ring

lemma fiveSphere : Occurs 5 2 :=
  ⟨exampleMap, fun i => ⟨exampleHom i, exampleLap i⟩, exampleNorm⟩

theorem allDegrees (m l : ℕ) :
    Occurs m l ↔ ∀ k : ℕ, 0 < k → Pass (table (m + 1) l) k := by
  rw [← grid]
  exact ⟨fromMap m l, fun ⟨x, hx, hs⟩ => toMap m l x hx hs⟩

end OMA.MO466499

open OMA.MO466499

theorem OMA.solution : type_of% @OMA.S_mo_466499.main := by
  exact ⟨fun m l _ => allDegrees m l, fiveSphere⟩

end
