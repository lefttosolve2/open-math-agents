import OMAReductions.R_Erdos30_erdos_30_R2_H2_R3
import Mathlib

/-!
The comparable-midpoint hypothesis follows from the diagonal midpoint
and two explicit dyadic-guided tests. A discrete maximum principle gives
the upper excess estimate. The Bose–Chowla dyadic anchors and the two
prescribed comparisons give the lower estimate.
-/


/- A discrete maximum principle for the midpoint at twice an integer radius. -/

namespace OMASidonMidpoint

open Filter
open scoped Topology

private theorem eventual_pow_ge {δ : ℝ} (hδ : 0 < δ) (T : ℝ) :
    ∃ K : ℕ, ∀ n ≥ K, T ≤ (n:ℝ)^δ := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  exact tendsto_atTop_atTop.mp h T

private theorem diagonal_gap_pos {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    0 < (2:ℝ)^δ - (1+(3:ℝ)^δ)/2 := by
  have concave := Real.strictConcaveOn_rpow hδ hδ1
  have h := concave.2 (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
    (show (3:ℝ) ∈ Set.Ici 0 by norm_num) (by norm_num : (1:ℝ) ≠ 3)
    (show 0 < (1/2:ℝ) by norm_num) (show 0 < (1/2:ℝ) by norm_num)
    (by norm_num : (1/2:ℝ)+1/2=1)
  norm_num [smul_eq_mul] at h ⊢
  linarith only [h]

/-- A monotone integer-indexed profile with sublinear upper excess satisfies
a power upper bound from the diagonal midpoint inequality alone. -/
theorem upper_of_diagonal (F : ℕ → ℝ) (hmono : Monotone F)
    (hsub : ∀ μ : ℝ, 0 < μ → ∃ M : ℕ, ∀ n ≥ M, F n - n ≤ μ*n)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hdiag : ∃ K : ℕ, ∀ s ≥ K, 2*F (2*s) ≤ F s+F (3*s)+(s:ℝ)^δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, F n-n ≤ C*(1+(n:ℝ)^δ) := by
  let γ := (2:ℝ)^δ - (1+(3:ℝ)^δ)/2
  have hγ : 0 < γ := diagonal_gap_pos hδ hδ1
  obtain ⟨K₀,h₀⟩ := hdiag
  obtain ⟨K₁,h₁⟩ := eventual_pow_ge hδ (2/γ)
  let K := max K₀ (max K₁ 1)
  let C : ℝ := 10/γ + max 0 (F (2*K)) + 1
  have hC : 0 < C := by positivity
  have hCsmall : F (2*K) ≤ C := by
    dsimp only [C]
    have h0 : 0 < 10/γ := by positivity
    linarith only [le_max_right 0 (F (2*K)),h0]
  have hCγ : 10 ≤ C*γ := by
    have hc : 10/γ ≤ C := by
      dsimp only [C]
      have hz : 0 ≤ max 0 (F (2*K)) := le_max_left _ _
      linarith
    exact (div_le_iff₀ hγ).mp hc
  have barrier (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (n : ℕ) :
      F n-n ≤ C*(1+(n:ℝ)^δ)+μ*n := by
    let D (m : ℕ) := F m-m-C*(1+(m:ℝ)^δ)-μ*m
    by_contra! bad
    have hbad : 0 < D n := by dsimp only [D]; linarith only [bad]
    obtain ⟨M,hM⟩ := hsub μ hμ
    let N := max n M
    have hnN : n ∈ Finset.range (N+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _))
    obtain ⟨m,hm,maximum⟩ := Finset.exists_max_image (Finset.range (N+1)) D ⟨n,hnN⟩
    have hpos : 0 < D m := hbad.trans_le (maximum n hnN)
    have maxD (a : ℕ) : D a ≤ D m := by
      by_cases h : a < N+1
      · exact maximum a (Finset.mem_range.mpr h)
      have htail : F a-a ≤ μ*a := hM a ((le_max_right n M).trans (by omega))
      have hterm : 0 ≤ C*(1+(a:ℝ)^δ) := by positivity
      have hnonpos : D a ≤ 0 := by dsimp only [D]; linarith only [htail,hterm]
      exact hnonpos.trans hpos.le
    have hmK : 2*K < m := by
      by_contra! hh
      have hmF := (hmono hh).trans hCsmall
      have hpow : 0 ≤ C*(m:ℝ)^δ := by positivity
      have hlin : 0 ≤ μ*m := by positivity
      have hm0 : (0:ℝ) ≤ m := by positivity
      dsimp only [D] at hpos
      rw [mul_add,mul_one] at hpos
      linarith only [hpos,hmF,hpow,hlin,hm0]
    let s := (m+1)/2
    have hsK : K ≤ s := by dsimp only [s]; omega
    have hs0 : 1 ≤ s := (le_max_right K₁ 1).trans ((le_max_right K₀ _).trans hsK)
    have hm2 : m ≤ 2*s := by dsimp only [s]; omega
    have h2m : 2*s ≤ m+1 := by dsimp only [s]; omega
    have hc1 := h₀ s ((le_max_left K₀ _).trans hsK)
    have hγs : 2 ≤ γ*(s:ℝ)^δ := by
      have hs1 := h₁ s ((le_max_left K₁ 1).trans ((le_max_right K₀ _).trans hsK))
      linarith only [(div_le_iff₀ hγ).mp hs1]
    have hsPow : 1 ≤ (s:ℝ)^δ := Real.one_le_rpow (by exact_mod_cast hs0) hδ.le
    have hoddPow : ((2*s:ℕ):ℝ)^δ ≤ (m:ℝ)^δ+1 := by
      calc
        _ ≤ ((m:ℝ)+1)^δ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2m) hδ.le
        _ ≤ _ := by
          simpa only [Real.one_rpow] using
            Real.rpow_add_le_add_rpow (by positivity : 0 ≤ (m:ℝ))
              (by norm_num : 0 ≤ (1:ℝ)) hδ.le hδ1.le
    have gap : (γ/2)*(s:ℝ)^δ ≤ (m:ℝ)^δ - ((s:ℝ)^δ+((3*s:ℕ):ℝ)^δ)/2 := by
      push_cast at hoddPow ⊢
      rw [Real.mul_rpow (by norm_num) (by positivity)] at hoddPow ⊢
      dsimp only [γ] at hγs ⊢
      linarith only [hoddPow,hγs]
    have cgap := mul_le_mul_of_nonneg_left gap hC.le
    have hbig : 5*(s:ℝ)^δ ≤ C*((m:ℝ)^δ-((s:ℝ)^δ+((3*s:ℕ):ℝ)^δ)/2) := by
      have hh := mul_le_mul_of_nonneg_right hCγ (Real.rpow_nonneg (Nat.cast_nonneg s) δ)
      linarith only [hh,cgap]
    have shift : (1+μ)*((2*s:ℕ)- (m:ℝ)) ≤ 2 := by
      have low : (0:ℝ) ≤ ((2*s:ℕ):ℝ)-m := by exact sub_nonneg.mpr (by exact_mod_cast hm2)
      have high : ((2*s:ℕ):ℝ)-m ≤ 1 := by
        have hh : ((2*s:ℕ):ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast h2m
        linarith only [hh]
      calc
        _ ≤ 2*(((2*s:ℕ):ℝ)-m) := mul_le_mul_of_nonneg_right (by linarith) low
        _ ≤ 2 := by linarith only [high]
    have hmF := hmono hm2
    have hmothers := add_le_add (maxD s) (maxD (3*s))
    dsimp only [D] at hmothers
    push_cast at shift hbig hmothers
    linarith only [hc1,hmF,hmothers,hbig,shift,hsPow]
  refine ⟨C,hC,fun n => le_of_forall_pos_le_add (fun ε hε => ?_)⟩
  let μ := min 1 (ε/((n:ℝ)+1))
  have hμ : 0 < μ := lt_min (by norm_num) (by positivity)
  have hμ1 : μ ≤ 1 := min_le_left _ _
  have hμn : μ*n ≤ ε := calc
    _ ≤ (ε/((n:ℝ)+1))*(n:ℝ) := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n)
    _ ≤ (ε/((n:ℝ)+1))*((n:ℝ)+1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [barrier μ hμ hμ1 n,hμn]

end OMASidonMidpoint


namespace OMASidonMidpoint

private theorem dyadic_window {s : ℕ} (hs : 1 ≤ s) :
    let q := 2^((2*s-1).log2+1)
    2*s ≤ q ∧ q < 4*s := by
  have h0 : 2*s-1 ≠ 0 := by omega
  have hlo := (Nat.log2_lt h0).mp (Nat.lt_succ_self (Nat.log2 (2*s-1)))
  have hhi := Nat.log2_self_le h0
  dsimp only
  rw [pow_succ] at hlo ⊢
  omega

private theorem scaled_pow_le {s x a : ℕ} {δ : ℝ}
    (hx : x ≤ a*s) (ha : 1 ≤ a) (hd : 0 ≤ δ) (hd1 : δ ≤ 1) :
    (x:ℝ)^δ ≤ (a:ℝ)*(s:ℝ)^δ := by
  have hr : (1:ℝ) ≤ a := by exact_mod_cast ha
  calc
    _ ≤ ((a:ℝ)*(s:ℝ))^δ :=
      Real.rpow_le_rpow (Nat.cast_nonneg x) (by exact_mod_cast hx) hd
    _ = (a:ℝ)^δ*(s:ℝ)^δ := Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg s)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg s) _)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr hd1

/-- Use one prescribed midpoint to reach a dyadic anchor, or at most two
when the first dyadic radius above twice the starting radius exceeds three
times that radius. -/
theorem lower_of_guided_midpoints (F : ℕ → ℝ) {δ C : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (upper : ∀ n : ℕ, F n-n ≤ C*(1+(n:ℝ)^δ))
    (anchor : ∀ k : ℕ, ((2^k : ℕ) : ℝ) ≤ F (2^k)) (K : ℕ)
    (first : ∀ s : ℕ, K ≤ s →
      let q := 2^((2*s-1).log2+1)
      let m := min q (3*s)
      2*F m ≤ F s+F (2*m-s)+(s:ℝ)^δ)
    (second : ∀ s : ℕ, K ≤ s →
      let q := 2^((2*s-1).log2+1)
      3*s<q → 2*F (2*q) ≤ F (3*s)+F (4*q-3*s)+((3*s:ℕ):ℝ)^δ) :
    ∀ s : ℕ, K ≤ s → 1 ≤ s → (s:ℝ)-F s ≤ (42*C+27)*(s:ℝ)^δ := by
  intro s hsK hs0
  let q : ℕ := 2^((2*s-1).log2+1)
  let m : ℕ := min q (3*s)
  obtain ⟨hqlo,hqhi⟩ := dyadic_window hs0
  have hqlo : 2*s≤q := hqlo
  have hqhi : q<4*s := hqhi
  have hmlo : 2*s≤ m := le_min hqlo (by omega)
  have hmhi : m≤3*s := min_le_right _ _
  have hS : 1 ≤ (s:ℝ)^δ := Real.one_le_rpow (by exact_mod_cast hs0) hδ.le
  have hupper (x : ℕ) (hx : x ≤ 13*s) : F x-x ≤ 14*C*(s:ℝ)^δ := by
    have hp : (x:ℝ)^δ ≤ (13:ℝ)*(s:ℝ)^δ := scaled_pow_le hx (by decide) hδ.le hδ1
    calc
      _ ≤ C*(1+(x:ℝ)^δ) := upper x
      _ ≤ C*(14*(s:ℝ)^δ) := mul_le_mul_of_nonneg_left (by linarith only [hp,hS]) hC
      _ = _ := by ring
  have hsum : ((2*m-s : ℕ):ℝ)+(s:ℝ)=2*(m:ℝ) := by
    exact_mod_cast (show 2*m-s+s=2*m by omega)
  have hmperfect : 2*F m ≤ F s+F (2*m-s)+(s:ℝ)^δ := first s hsK
  have hUp := hupper (2*m-s) (by omega)
  have mid_lower : (m:ℝ)-F m ≤ (14*C+13)*(s:ℝ)^δ := by
    by_cases hgood : q≤3*s
    · have hm : m=q := min_eq_left hgood
      have ha : (q:ℝ) ≤ F q := anchor _
      rw [hm]
      have hp : 0 ≤ (14*C+13)*(s:ℝ)^δ := by positivity
      linarith only [ha,hp]
    have hm : m=3*s := min_eq_right (by omega)
    have hA : 2*q=2^((2*s-1).log2+1+1) :=
      (pow_succ' (2:ℕ) ((2*s-1).log2+1)).symm
    have ha := anchor ((2*s-1).log2+1+1)
    rw [←hA] at ha
    have hmid : 2*F (2*q) ≤ F (3*s)+F (4*q-3*s)+((3*s:ℕ):ℝ)^δ :=
      second s hsK (by omega)
    have fit : 4*q-3*s ≤ 13*s := by
      have limit := Nat.mul_le_mul_left 4 hqhi.le
      omega
    have hu := hupper (4*q-3*s) fit
    have hp : ((3*s:ℕ):ℝ)^δ ≤ (13:ℝ)*(s:ℝ)^δ := scaled_pow_le (a:=13) (by omega) (by decide) hδ.le hδ1
    have hsum' : ((4*q-3*s:ℕ):ℝ)+((3*s:ℕ):ℝ)=2*((2*q:ℕ):ℝ) := by
      exact_mod_cast (show 4*q-3*s+3*s=2*(2*q) by omega)
    rw [hm]
    linarith only [ha,hmid,hu,hp,hsum']
  linarith only [hmperfect,hUp,hsum,mid_lower]

end OMASidonMidpoint

-- Source: checked Bose–Chowla development in desk note #1866944.

/- Bose's quadratic construction at every finite-field cardinality. -/

namespace DyadicSidon

open Polynomial
open scoped IntermediateField

/-- The affine products at a point outside the base field determine the pair of offsets. -/
private theorem affine_products_unique {F L : Type*} [Field F] [Field L] [Algebra F L]
    (t : L) (ht : ∀ r : F, t ≠ algebraMap F L r) {u v w z : F}
    (h : (t - algebraMap F L u) * (t - algebraMap F L v) =
      (t - algebraMap F L w) * (t - algebraMap F L z)) :
    (u = w ∧ v = z) ∨ (u = z ∧ v = w) := by
  let A := u + v - (w + z)
  let B := u * v - w * z
  have hLinear : t * algebraMap F L A = algebraMap F L B := by
    dsimp [A, B]
    simp only [map_sub, map_add, map_mul]
    linear_combination -h
  have hA : A = 0 := by
    by_contra hne
    have hmap : algebraMap F L A ≠ 0 := (_root_.map_ne_zero (algebraMap F L)).mpr hne
    apply ht (B / A)
    rw [map_div₀]
    exact (eq_div_iff hmap).mpr hLinear
  have hB : B = 0 := by
    apply (algebraMap F L).injective
    simpa [hA] using hLinear.symm
  have hSum : u + v = w + z := sub_eq_zero.mp hA
  have hProd : u * v = w * z := sub_eq_zero.mp hB
  have hRoot : (u - w) * (u - z) = 0 := by
    linear_combination u * hSum - hProd
  rcases mul_eq_zero.mp hRoot with h | h
  · have hu := sub_eq_zero.mp h
    exact Or.inl ⟨hu, by linear_combination hSum - hu⟩
  · have hu := sub_eq_zero.mp h
    exact Or.inr ⟨hu, by linear_combination hSum - hu⟩

/-- A multiplicative generator of the extension generates it as a field. -/
private theorem adjoin_eq_top_of_generator {F L : Type*} [Field F] [Field L] [Algebra F L]
    (g : Lˣ) (hg : ∀ x : Lˣ, x ∈ Subgroup.zpowers g) : F⟮(g : L)⟯ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  by_cases hx : x = 0
  · rw [hx]
    exact F⟮(g : L)⟯.zero_mem
  obtain ⟨j, hj⟩ := Set.mem_range.mp (hg (Units.mk0 x hx))
  rw [show x = (g : L) ^ j by norm_cast; rw [hj, Units.val_mk0]]
  exact zpow_mem (IntermediateField.mem_adjoin_simple_self F (E := L) (g : L)) j

/-- Positive representatives of a cyclic Sidon set of size q and modulus q^2-1. -/
theorem exists_modular_sidon (F : Type*) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] :
    ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 (Nat.card F ^ 2 - 1) ∧ A.card = Nat.card F ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a + b ≡ c + d [MOD Nat.card F ^ 2 - 1] →
        (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  let L := FiniteField.Extension F p 2
  let : Field L := inferInstanceAs (Field (FiniteField.Extension F p 2))
  let : Algebra F L := inferInstanceAs (Algebra F (FiniteField.Extension F p 2))
  let : Finite L := inferInstanceAs (Finite (FiniteField.Extension F p 2))
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hDegree : (minpoly F (g : L)).natDegree = 2 := by
    rw [(Field.primitive_element_iff_minpoly_natDegree_eq F (g : L)).mp
      (adjoin_eq_top_of_generator (F := F) g hg)]
    exact FiniteField.finrank_extension F p 2
  have hOutside (x : F) : (g : L) ≠ algebraMap F L x := by
    intro h
    have hd : minpoly F (g : L) ∣ (X - C x : F[X]) := minpoly.dvd F (g : L) (by rw [map_sub, aeval_X, aeval_C, h, sub_self])
    have hle := natDegree_le_of_dvd hd (X_sub_C_ne_zero x)
    rw [hDegree, natDegree_X_sub_C] at hle
    omega
  have hOrder : orderOf g = Nat.card F ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
    exact congrArg (fun n : ℕ => n - 1) (FiniteField.natCard_extension F p 2)
  have hExp (x : F) : ∃ i : ℕ, i < Nat.card F ^ 2 - 1 ∧
      (g : L) ^ i = (g : L) - algebraMap F L x := by
    let v := Units.mk0 ((g : L) - algebraMap F L x) (sub_ne_zero.mpr (hOutside x))
    obtain ⟨i, hi⟩ := mem_powers_iff_mem_zpowers.mpr (hg v)
    refine ⟨i % orderOf g, ?_, ?_⟩
    · rw [← hOrder]
      exact Nat.mod_lt _ (orderOf_pos g)
    · have hshort : g ^ (i % orderOf g) = v := (pow_mod_orderOf g i).trans hi
      have hval : ((g ^ (i % orderOf g) : Lˣ) : L) = (v : L) := congrArg Units.val hshort
      exact hval
  choose exponent hlt hpow using hExp
  let rep (x : F) : ℕ := exponent x + 1
  have hRep (x : F) : (g : L) ^ rep x = (g : L) * ((g : L) - algebraMap F L x) := by
    change (g : L) ^ (exponent x + 1) = _
    rw [pow_succ', hpow]
  have hInj : Function.Injective rep := by
    intro x y h
    have hp := (hRep x).symm.trans ((congrArg (fun n : ℕ => (g : L) ^ n) h).trans (hRep y))
    exact (algebraMap F L).injective (sub_right_inj.mp (mul_left_cancel₀ g.ne_zero hp))
  let A := Finset.univ.image rep
  refine ⟨A, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt (hlt x)⟩
  · change (Finset.univ.image rep).card = Nat.card F
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Nat.card_eq_fintype_card]
  · intro a ha b hb c hc d hd hEq
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hd
    have hpowers : g ^ (rep x + rep y) = g ^ (rep z + rep w) := by
      rw [← pow_mod_orderOf g (rep x + rep y), ← pow_mod_orderOf g (rep z + rep w), hOrder]
      exact congrArg (fun n : ℕ => g ^ n) hEq
    have hProducts := congrArg (fun u : Lˣ => (u : L)) hpowers
    push_cast at hProducts
    simp only [pow_add, hRep] at hProducts
    have hx : (g : L) ≠ 0 := g.ne_zero
    have hPair : ((g : L) - algebraMap F L x) * ((g : L) - algebraMap F L y) =
        ((g : L) - algebraMap F L z) * ((g : L) - algebraMap F L w) := by
      apply mul_left_cancel₀ (mul_ne_zero hx hx)
      simpa only [mul_mul_mul_comm] using hProducts
    rcases affine_products_unique (g : L) hOutside hPair with h | h
    · exact Or.inl ⟨congrArg rep h.1, congrArg rep h.2⟩
    · exact Or.inr ⟨congrArg rep h.1, congrArg rep h.2⟩

theorem field_square_anchor (F : Type*) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] : Nat.card F ≤ Erdos30.h (Nat.card F ^ 2) := by
  obtain ⟨A, hA, hc, hMod⟩ := exists_modular_sidon F p
  have hSidon : IsSidon (A : Set ℕ) := by
    intro i hi j hj u hu v hv hEq
    exact hMod i hi u hu j hj v hv (hEq ▸ Nat.ModEq.refl _)
  have hSub : A ⊆ Finset.Icc 1 (Nat.card F ^ 2) :=
    hA.trans (Finset.Icc_subset_Icc_right (Nat.sub_le _ _))
  calc
    Nat.card F = A.card := hc.symm
    _ ≤ Erdos30.h (Nat.card F ^ 2) := by
      unfold Erdos30.h Finset.maxSidonSubsetCard
      exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hSub, hSidon⟩)

theorem dyadic_square_anchor (k : ℕ) : 2 ^ k ≤ Erdos30.h ((2 ^ k) ^ 2) := by
  cases k with
  | zero =>
    have hc : 1 ≤ Erdos30.h 1 := by
      unfold Erdos30.h Finset.maxSidonSubsetCard
      have hS : IsSidon (({1} : Finset ℕ) : Set ℕ) := by simp [IsSidon]
      have hA : ({1} : Finset ℕ) ⊆ Finset.Icc 1 1 := by simp
      simpa using (Finset.le_sup (f := Finset.card)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hS⟩))
    simpa using hc
  | succ k =>
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h := field_square_anchor (GaloisField 2 (k + 1)) 2
    rwa [GaloisField.card 2 (k + 1) (by omega)] at h


end DyadicSidon

namespace OMA.R_Erdos30_erdos_30_R2_H2_R3_H2_R1

open OMA.R_Erdos30_erdos_30_R2
open OMASidonMidpoint

private theorem sidon_sublinear_upper (μ : ℝ) (hμ : 0 < μ) :
    ∃ M : ℕ, ∀ n ≥ M, (Erdos30.h (n^2):ℝ)-n ≤ μ*n := by
  obtain ⟨K,hK⟩ := OMASidonMidpoint.eventual_pow_ge (show 0 < (1/2:ℝ) by norm_num) (2/μ)
  refine ⟨max K 1,?_⟩
  intro n hn
  have h := hK n ((le_max_left K 1).trans hn)
  rw [←Real.sqrt_eq_rpow] at h
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast ((le_max_right K 1).trans hn)
  have hs1 : 1 ≤ Real.sqrt n :=
    (Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)).mpr (by simpa using hn1)
  have ht : 2 ≤ Real.sqrt n*μ := (div_le_iff₀ hμ).mp h
  have hm := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg n)
  have hp : 2*Real.sqrt n ≤ μ*(Real.sqrt n)^2 := by nlinarith only [hm]
  rw [Real.sq_sqrt (Nat.cast_nonneg n)] at hp
  linarith only [hp,hs1,square_upper n]

/-- Only the diagonal midpoint with radii s, 2s and 3s. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ s ≥ K,
    2*(Erdos30.h ((2*s)^2):ℝ) ≤ Erdos30.h (s^2) +
      (Erdos30.h ((3*s)^2):ℝ) + (s:ℝ)^η

/-- At each radius s, compare at the first dyadic radius above 2s,
capped at 3s. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ s ≥ K,
    let q := 2^((2*s-1).log2+1)
    let m := min q (3*s)
    2*(Erdos30.h (m^2):ℝ) ≤ Erdos30.h (s^2) +
      (Erdos30.h ((2*m-s)^2):ℝ) + (s:ℝ)^η

/-- When the first dyadic radius above 2s exceeds 3s, compare at
twice that dyadic radius with initial radius 3s. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ s ≥ K,
    let q := 2^((2*s-1).log2+1)
    3*s < q →
    2*(Erdos30.h ((2*q)^2):ℝ) ≤ Erdos30.h ((3*s)^2) +
      (Erdos30.h ((4*q-3*s)^2):ℝ) + ((3*s:ℕ):ℝ)^η

theorem main : H1 → H2 → H3 → OMA.R_Erdos30_erdos_30_R2_H2_R3.H2 := by
  intro h1 h2 h3 η hη
  let δ : ℝ := min (η/2) (1/2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hηδ : δ < η := (min_le_left _ _).trans_lt (by linarith)
  let F (n : ℕ) : ℝ := Erdos30.h (n^2)
  have hm : Monotone F := by
    intro a b h
    change (Erdos30.h (a^2):ℝ) ≤ Erdos30.h (b^2)
    exact_mod_cast h_mono (Nat.pow_le_pow_left h 2)
  obtain ⟨C,hC,upper⟩ := upper_of_diagonal F hm sidon_sublinear_upper hδ hδ1 (h1 δ hδ)
  obtain ⟨K₂,step₂⟩ := h2 δ hδ
  obtain ⟨K₃,step₃⟩ := h3 δ hδ
  let K := max K₂ K₃
  let D : ℝ := 42*C+27
  have hd : 0 ≤ D := by positivity
  have anchors (k : ℕ) : ((2^k:ℕ):ℝ) ≤ F (2^k) := by
    change ((2^k:ℕ):ℝ) ≤ (Erdos30.h ((2^k)^2):ℝ)
    exact_mod_cast DyadicSidon.dyadic_square_anchor k
  have lower : ∀ n ≥ K, 1 ≤ n → (n:ℝ)-F n ≤ D*(n:ℝ)^δ :=
    lower_of_guided_midpoints F hC.le hδ hδ1.le upper anchors K
      (fun n hn => step₂ n ((le_max_left _ _).trans hn))
      (fun n hn => step₃ n ((le_max_right _ _).trans hn))
  obtain ⟨L,hL⟩ := OMASidonMidpoint.eventual_pow_ge (sub_pos.mpr hηδ) (8*C+6*D)
  refine ⟨max K (max L 1),?_⟩
  intro s t hs hst ht
  have hs1 : 1 ≤ s := (le_max_right L 1).trans ((le_max_right K _).trans hs)
  have hk : K ≤ s := (le_max_left K _).trans hs
  have hsy : s ≤ s+2*t := by omega
  have hsPow : 1 ≤ (s:ℝ)^δ := Real.one_le_rpow (by exact_mod_cast hs1) hδ.le
  have midPow : ((s+t:ℕ):ℝ)^δ ≤ (3:ℝ)*(s:ℝ)^δ :=
    scaled_pow_le (a:=3) (by omega) (by decide) hδ.le hδ1.le
  have rightPow : ((s+2*t:ℕ):ℝ)^δ ≤ (5:ℝ)*(s:ℝ)^δ :=
    scaled_pow_le (a:=5) (by omega) (by decide) hδ.le hδ1.le
  have hi : F (s+t)-(s+t:ℕ) ≤ 4*C*(s:ℝ)^δ := by
    calc
      _ ≤ C*(1+((s+t:ℕ):ℝ)^δ) := upper (s+t)
      _ ≤ C*(4*(s:ℝ)^δ) := mul_le_mul_of_nonneg_left (by linarith only [midPow,hsPow]) hC.le
      _ = _ := by ring
  have hlowL := lower s hk hs1
  have hlowR : ((s+2*t:ℕ):ℝ)-F (s+2*t) ≤ 5*D*(s:ℝ)^δ := by
    calc
      _ ≤ D*((s+2*t:ℕ):ℝ)^δ := lower _ (hk.trans hsy) (hs1.trans hsy)
      _ ≤ D*(5*(s:ℝ)^δ) := mul_le_mul_of_nonneg_left rightPow hd
      _ = _ := by ring
  have hdef : 2*F (s+t) ≤ F s+F (s+2*t)+(8*C+6*D)*(s:ℝ)^δ := by
    push_cast at hi hlowR
    linarith only [hi,hlowL,hlowR]
  have hsL : L ≤ s := (le_max_left L 1).trans ((le_max_right K _).trans hs)
  have htiny := mul_le_mul_of_nonneg_right (hL s hsL) (Real.rpow_nonneg (Nat.cast_nonneg s) δ)
  rw [←Real.rpow_add (by positivity : 0 < (s:ℝ)), sub_add_cancel] at htiny
  change 2*F (s+t) ≤ F s+F (s+2*t)+(s:ℝ)^η
  exact hdef.trans (by linarith only [htiny])

end OMA.R_Erdos30_erdos_30_R2_H2_R3_H2_R1
