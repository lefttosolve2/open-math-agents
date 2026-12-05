import OMAStatements.S_mo_446769
import Mathlib

/-!
Counterexample: over `ℚ`, `q = -1` and `U = x₁² + x₂³`. The algebra
`B = ℚ⟨x, y⟩ / (xy + yx, x² + y³)` has basis `1, x, y, yx, y², y²x, y³, y⁴, y⁵`, socle
spanned by `y⁵`, and the coefficient of `y⁵` is a Frobenius form.

The coefficient of `y⁵` is computed through the left regular representation of `B`, written
as two explicit endomorphisms of `ℚ⁹`. Spanning by the nine basis words, and the vanishing of
words of length `6`, come from a length filtration of `B`.
-/

namespace OMA.P_mo_446769

open OMA.S_mo_446769

abbrev FA := FreeAlgebra ℚ (Fin 2)

noncomputable abbrev x : FA := FreeAlgebra.ι ℚ 0
noncomputable abbrev y : FA := FreeAlgebra.ι ℚ 1

noncomputable def U : FA := x * x + y * y * y

noncomputable abbrev I : TwoSidedIdeal FA := relIdeal ℚ (-1) U

abbrev B := I.ringCon.Quotient

noncomputable abbrev mk : FA →ₐ[ℚ] B := I.ringCon.mkₐ ℚ

noncomputable abbrev aug : FA →ₐ[ℚ] ℚ := FreeAlgebra.algebraMapInv

lemma mk_surj (b : B) : ∃ p, mk p = b := by
  obtain ⟨p, rfl⟩ := RingCon.mk'_surjective I.ringCon b
  exact ⟨p, rfl⟩

lemma mk_eq_zero_iff (p : FA) : mk p = 0 ↔ p ∈ I := by
  rw [TwoSidedIdeal.mem_iff, ← RingCon.eq]
  rfl

/-! ### Relations in a general `ℚ`-algebra -/

section rel
variable {R : Type} [Ring R] [Algebra ℚ R] (a b : R)

lemma r_yx (hr : a * b = -(b * a)) (hU : a * a = -(b * b * b)) : b * b * b * a = 0 := by
  have h1 : a * (b * b) = b * b * a := by
    rw [← mul_assoc, hr, neg_mul, mul_assoc, hr, mul_neg, neg_neg, mul_assoc]
  have h2 : a * (b * b * b) = -(b * b * b * a) := by
    rw [← mul_assoc, h1, mul_assoc, hr, mul_neg, ← mul_assoc]
  have ht : b * b * b = -(a * a) := by rw [hU, neg_neg]
  have h3 : a * (b * b * b) = b * b * b * a := by
    rw [ht, mul_neg, neg_mul, mul_assoc]
  have h4 : (2 : ℚ) • (b * b * b * a) = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h3]; rw [h2, neg_add_cancel]
  exact (smul_eq_zero.1 h4).resolve_left two_ne_zero

lemma r_xt (hr : a * b = -(b * a)) (hU : a * a = -(b * b * b)) : a * (b * b * b) = 0 := by
  have h1 : a * (b * b) = b * b * a := by
    rw [← mul_assoc, hr, neg_mul, mul_assoc, hr, mul_neg, neg_neg, mul_assoc]
  rw [← mul_assoc, h1, mul_assoc, hr, mul_neg, ← mul_assoc, r_yx a b hr hU, neg_zero]

end rel

/-! ### The left regular representation on `ℚ⁹` -/

abbrev V := Fin 9 → ℚ

def Xf (v : V) : V := ![0, v 0, 0, -v 2, 0, v 4, -v 1, v 3, -v 5]
def Yf (v : V) : V := ![0, 0, v 0, v 1, v 2, v 3, v 4, v 6, v 7]

def XL : Module.End ℚ V where
  toFun := Xf
  map_add' u v := by funext i; fin_cases i <;> simp [Xf] <;> ring
  map_smul' c v := by funext i; fin_cases i <;> simp [Xf]

def YL : Module.End ℚ V where
  toFun := Yf
  map_add' u v := by funext i; fin_cases i <;> simp [Yf]
  map_smul' c v := by funext i; fin_cases i <;> simp [Yf]

noncomputable def φ : FA →ₐ[ℚ] Module.End ℚ V := FreeAlgebra.lift ℚ ![XL, YL]

@[simp] lemma φx : φ x = XL := by simp [φ]
@[simp] lemma φy : φ y = YL := by simp [φ]
@[simp] lemma XL_apply (v : V) : XL v = Xf v := rfl
@[simp] lemma YL_apply (v : V) : YL v = Yf v := rfl

lemma φ_I : ∀ z ∈ I, φ z = 0 := by
  intro z hz
  have h : I ≤ TwoSidedIdeal.ker φ := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker φ] <;>
      refine LinearMap.ext fun v => funext fun i => ?_ <;>
      fin_cases i <;> simp [U, Xf, Yf]
  exact (TwoSidedIdeal.mem_ker φ).1 (TwoSidedIdeal.le_iff.1 h hz)

noncomputable def φb : B →+* Module.End ℚ V :=
  I.ringCon.lift φ.toRingHom fun a b hab => by
    rw [RingCon.ker_apply]
    have := φ_I _ ((TwoSidedIdeal.rel_iff _ _ _).1 hab)
    rwa [map_sub, sub_eq_zero] at this

@[simp] lemma φb_mk (p : FA) : φb (mk p) = φ p := rfl

@[simp] lemma φb_coe (p : FA) : φb (p : B) = φ p := rfl

lemma φb_smul (c : ℚ) (b : B) : φb (c • b) = c • φb b := by
  obtain ⟨p, rfl⟩ := mk_surj b
  rw [← map_smul, φb_mk, φb_mk, map_smul]

/-! ### Relations in `B` -/

noncomputable abbrev xb : B := mk x
noncomputable abbrev yb : B := mk y

lemma hr : xb * yb = -(yb * xb) := by
  have : mk (x * y - (-1 : ℚ) • (y * x)) = 0 :=
    (mk_eq_zero_iff _).2 (TwoSidedIdeal.subset_span (Set.mem_insert _ _))
  simpa [add_eq_zero_iff_eq_neg] using this

lemma hU : xb * xb = -(yb * yb * yb) := by
  have : mk U = 0 := (mk_eq_zero_iff _).2 (TwoSidedIdeal.subset_span (by simp))
  simpa [U, add_eq_zero_iff_eq_neg] using this

lemma tx : yb * yb * yb * xb = 0 := r_yx xb yb hr hU
lemma xt : xb * (yb * yb * yb) = 0 := r_xt xb yb hr hU

/-! ### Basis words and the length filtration -/

noncomputable def w : Fin 9 → FA :=
  ![1, x, y, y * x, y * y, y * y * x, y * y * y, y * y * y * y, y * y * y * y * y]

noncomputable def v (k : Fin 9) : B := mk (w k)

def len : Fin 9 → ℕ := ![0, 1, 1, 2, 2, 3, 3, 4, 5]

noncomputable def S (k : ℕ) : Submodule ℚ B := Submodule.span ℚ (v '' {j | k ≤ len j})

lemma S_anti {a b : ℕ} (h : a ≤ b) : S b ≤ S a :=
  Submodule.span_mono (Set.image_mono fun _ hj => le_trans h hj)

lemma v_mem {k : ℕ} (j : Fin 9) (h : k ≤ len j) : v j ∈ S k :=
  Submodule.subset_span ⟨j, h, rfl⟩

lemma v_vals : v 0 = 1 ∧ v 1 = xb ∧ v 2 = yb ∧ v 3 = yb * xb ∧ v 4 = yb * yb ∧
    v 5 = yb * yb * xb ∧ v 6 = yb * yb * yb ∧ v 7 = yb * yb * yb * yb ∧
    v 8 = yb * yb * yb * yb * yb := by
  simp [v, w]

lemma gx : ∀ j, xb * v j ∈ S (len j + 1) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := v_vals
  have h45 : xb * (yb * yb) = yb * yb * xb := by
    rw [← mul_assoc, hr, neg_mul, mul_assoc, hr, mul_neg, neg_neg, mul_assoc]
  have g0 : xb * v 0 ∈ S (len 0 + 1) := by
    rw [h0, mul_one, ← h1]; exact v_mem 1 (by decide)
  have g1 : xb * v 1 ∈ S (len 1 + 1) := by
    rw [h1, hU, ← h6]; exact neg_mem (v_mem 6 (by decide))
  have g2 : xb * v 2 ∈ S (len 2 + 1) := by
    rw [h2, hr, ← h3]; exact neg_mem (v_mem 3 (by decide))
  have g3 : xb * v 3 ∈ S (len 3 + 1) := by
    have : xb * (yb * xb) = yb * yb * yb * yb := by
      rw [← mul_assoc, hr, neg_mul, mul_assoc, hU, mul_neg, neg_neg]; simp only [mul_assoc]
    rw [h3, this, ← h7]; exact v_mem 7 (by decide)
  have g4 : xb * v 4 ∈ S (len 4 + 1) := by
    rw [h4, h45, ← h5]; exact v_mem 5 (by decide)
  have g5 : xb * v 5 ∈ S (len 5 + 1) := by
    have : xb * (yb * yb * xb) = -(yb * yb * yb * yb * yb) := by
      rw [← mul_assoc, h45, mul_assoc, hU]; simp only [mul_neg, mul_assoc]
    rw [h5, this, ← h8]; exact neg_mem (v_mem 8 (by decide))
  have g6 : xb * v 6 ∈ S (len 6 + 1) := by
    rw [h6, xt]; exact zero_mem _
  have g7 : xb * v 7 ∈ S (len 7 + 1) := by
    rw [h7, ← mul_assoc, xt, zero_mul]; exact zero_mem _
  have g8 : xb * v 8 ∈ S (len 8 + 1) := by
    rw [h8, ← mul_assoc, ← mul_assoc, xt, zero_mul, zero_mul]; exact zero_mem _
  intro j
  fin_cases j
  exacts [g0, g1, g2, g3, g4, g5, g6, g7, g8]

lemma gy : ∀ j, yb * v j ∈ S (len j + 1) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := v_vals
  have g0 : yb * v 0 ∈ S (len 0 + 1) := by
    rw [h0, mul_one, ← h2]; exact v_mem 2 (by decide)
  have g1 : yb * v 1 ∈ S (len 1 + 1) := by
    rw [h1, ← h3]; exact v_mem 3 (by decide)
  have g2 : yb * v 2 ∈ S (len 2 + 1) := by
    rw [h2, ← h4]; exact v_mem 4 (by decide)
  have g3 : yb * v 3 ∈ S (len 3 + 1) := by
    rw [h3, ← mul_assoc, ← h5]; exact v_mem 5 (by decide)
  have g4 : yb * v 4 ∈ S (len 4 + 1) := by
    rw [h4, ← mul_assoc, ← h6]; exact v_mem 6 (by decide)
  have g5 : yb * v 5 ∈ S (len 5 + 1) := by
    rw [h5]; simp only [← mul_assoc]; rw [tx]; exact zero_mem _
  have g6 : yb * v 6 ∈ S (len 6 + 1) := by
    rw [h6]; simp only [← mul_assoc]; rw [← h7]; exact v_mem 7 (by decide)
  have g7 : yb * v 7 ∈ S (len 7 + 1) := by
    rw [h7]; simp only [← mul_assoc]; rw [← h8]; exact v_mem 8 (by decide)
  have g8 : yb * v 8 ∈ S (len 8 + 1) := by
    have : yb * (yb * yb * yb * yb * yb) = -(yb * yb * yb * xb * xb) := by
      rw [mul_assoc (yb * yb * yb) xb xb, hU]
      simp only [mul_neg, neg_neg, mul_assoc]
    rw [h8, this, tx, zero_mul, neg_zero]; exact zero_mem _
  intro j
  fin_cases j
  exacts [g0, g1, g2, g3, g4, g5, g6, g7, g8]

lemma gen_step (i : Fin 2) (j : Fin 9) : mk (FreeAlgebra.ι ℚ i) * v j ∈ S (len j + 1) := by
  fin_cases i
  exacts [gx j, gy j]

lemma gen_mul (i : Fin 2) (k : ℕ) : ∀ s ∈ S k, mk (FreeAlgebra.ι ℚ i) * s ∈ S (k + 1) := by
  intro s hs
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨j, hj, rfl⟩ := hs
    exact S_anti (Nat.succ_le_succ hj) (gen_step i j)
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

lemma step (p : FA) : ∀ k, ∀ s ∈ S k, mk p * s - aug p • s ∈ S (k + 1) := by
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    intro k s _
    rw [AlgHom.commutes, ← Algebra.smul_def]
    simp [aug]
  | grade1 i =>
    intro k s hs
    have : aug (FreeAlgebra.ι ℚ i) = 0 := by simp [aug, FreeAlgebra.algebraMapInv]
    rw [this, zero_smul, sub_zero]
    exact gen_mul i k s hs
  | mul a b ha hb =>
    intro k s hs
    have ht := hb k s hs
    have hat : mk a * (mk b * s - aug b • s) ∈ S (k + 1) := by
      have e : mk a * (mk b * s - aug b • s) =
          (mk a * (mk b * s - aug b • s) - aug a • (mk b * s - aug b • s)) +
            aug a • (mk b * s - aug b • s) := by abel
      rw [e]
      exact add_mem (S_anti (Nat.le_succ _) (ha _ _ ht)) (Submodule.smul_mem _ _ ht)
    have e : mk (a * b) * s - aug (a * b) • s =
        mk a * (mk b * s - aug b • s) + aug b • (mk a * s - aug a • s) := by
      rw [map_mul, map_mul, mul_sub, mul_smul_comm, smul_sub, smul_smul, mul_assoc, mul_comm]
      abel
    rw [e]
    exact add_mem hat (Submodule.smul_mem _ _ (ha k s hs))
  | add a b ha hb =>
    intro k s hs
    have e : mk (a + b) * s - aug (a + b) • s =
        (mk a * s - aug a • s) + (mk b * s - aug b • s) := by
      rw [map_add, map_add, add_mul, add_smul]; abel
    rw [e]
    exact add_mem (ha k s hs) (hb k s hs)

lemma one_mem_S : (1 : B) ∈ S 0 := v_vals.1 ▸ v_mem 0 le_rfl

lemma mk_mem_S0 (p : FA) : mk p ∈ S 0 := by
  have h := step p 0 1 one_mem_S
  have e : mk p = (mk p * 1 - aug p • (1 : B)) + aug p • (1 : B) := by rw [mul_one]; abel
  rw [e]
  exact add_mem (S_anti (Nat.zero_le 1) h) (Submodule.smul_mem _ _ one_mem_S)

lemma S0_eq : S 0 = Submodule.span ℚ (Set.range v) := by
  rw [S, ← Set.image_univ]
  congr 2
  ext j
  simp

lemma span_top : Submodule.span ℚ (Set.range v) = ⊤ := by
  rw [eq_top_iff]
  intro b _
  obtain ⟨p, rfl⟩ := mk_surj b
  rw [← S0_eq]
  exact mk_mem_S0 p

/-! ### Admissibility -/

lemma mem_aug (p : FA) : p ∈ augIdeal ℚ ↔ aug p = 0 := by
  simp [augIdeal, aug]

lemma S6 : S 6 = ⊥ := by
  rw [S, Submodule.span_eq_bot]
  rintro _ ⟨j, hj, rfl⟩
  exact absurd hj (by fin_cases j <;> simp [len])

noncomputable def T (m : ℕ) : Submodule ℚ FA where
  carrier := {p | ∀ k, ∀ s ∈ S k, mk p * s ∈ S (k + m)}
  add_mem' ha hb k s hs := by rw [map_add, add_mul]; exact add_mem (ha k s hs) (hb k s hs)
  zero_mem' k s _ := by rw [map_zero, zero_mul]; exact zero_mem _
  smul_mem' c p hp k s hs := by
    rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ c (hp k s hs)

lemma aug_le_T : augIdeal ℚ ≤ T 1 := by
  intro p hp k s hs
  have h := step p k s hs
  rwa [(mem_aug p).1 hp, zero_smul, sub_zero] at h

lemma pow_le_T (m : ℕ) : augIdeal ℚ ^ (m + 1) ≤ T (m + 1) := by
  induction m with
  | zero => rw [zero_add, pow_one]; exact aug_le_T
  | succ m ih =>
    rw [pow_succ]
    refine Submodule.mul_le.2 fun p hp q hq k s hs => ?_
    have h1 := aug_le_T hq k s hs
    have h2 := ih hp (k + 1) _ h1
    rw [map_mul, mul_assoc]
    convert h2 using 2
    omega

lemma admissible : IsAdmissible ℚ (relIdeal ℚ (-1) U) := by
  refine ⟨6, by norm_num, ?_, ?_⟩
  · intro p hp
    have h := pow_le_T 5 hp 0 1 one_mem_S
    rw [mul_one, S6, Submodule.mem_bot] at h
    exact (mk_eq_zero_iff p).1 h
  · intro z hz
    have hx : x ∈ augIdeal ℚ := (mem_aug _).2 (by simp [aug, FreeAlgebra.algebraMapInv])
    have hy : y ∈ augIdeal ℚ := (mem_aug _).2 (by simp [aug, FreeAlgebra.algebraMapInv])
    have hl : ∀ (a m : FA), m ∈ augIdeal ℚ → a * m ∈ augIdeal ℚ := fun a m hm => by
      rw [mem_aug] at hm ⊢; rw [map_mul, hm, mul_zero]
    have hrr : ∀ (a m : FA), m ∈ augIdeal ℚ → m * a ∈ augIdeal ℚ := fun a m hm => by
      rw [mem_aug] at hm ⊢; rw [map_mul, hm, zero_mul]
    simp only [SetLike.mem_coe] at hz ⊢
    induction hz using TwoSidedIdeal.span_induction with
    | mem z hz =>
      rw [pow_two]
      rcases hz with rfl | rfl
      · exact sub_mem (Submodule.mul_mem_mul hx hy)
          (Submodule.smul_mem _ _ (Submodule.mul_mem_mul hy hx))
      · exact add_mem (Submodule.mul_mem_mul hx hx)
          (Submodule.mul_mem_mul (hl _ _ hy) hy)
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | neg a _ ha => exact neg_mem ha
    | left_absorb a z _ hz =>
      rw [pow_two] at hz ⊢
      have : augIdeal ℚ * augIdeal ℚ ≤
          (augIdeal ℚ * augIdeal ℚ).comap (LinearMap.mulLeft ℚ a) :=
        Submodule.mul_le.2 fun m hm n hn => by
          simp only [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc]
          exact Submodule.mul_mem_mul (hl a m hm) hn
      exact this hz
    | right_absorb b z _ hz =>
      rw [pow_two] at hz ⊢
      have : augIdeal ℚ * augIdeal ℚ ≤
          (augIdeal ℚ * augIdeal ℚ).comap (LinearMap.mulRight ℚ b) :=
        Submodule.mul_le.2 fun m hm n hn => by
          simp only [Submodule.mem_comap, LinearMap.mulRight_apply, mul_assoc]
          exact Submodule.mul_mem_mul hm (hrr b n hn)
      exact this hz

/-! ### The Frobenius form -/

def e0 : V := Pi.single 0 1

lemma φw_e0 (k : Fin 9) : φ (w k) e0 = Pi.single k 1 := by
  funext j
  fin_cases k <;> fin_cases j <;> simp [w, e0, Xf, Yf]

noncomputable def l : B →ₗ[ℚ] ℚ where
  toFun b := φb b e0 8
  map_add' a b := by simp
  map_smul' c b := by simp [φb_smul]

lemma coeff (b : B) : b = ∑ k, φb b e0 k • v k := by
  have hb : b ∈ Submodule.span ℚ (Set.range v) := by rw [span_top]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hb
  have : φb b e0 = c := by
    rw [← hc]
    funext j
    simp [map_sum, φb_smul, v, φw_e0, Pi.single_apply]
  rw [this, hc]

lemma u_ne (a : B) (ha : a ≠ 0) : φb a e0 ≠ 0 := by
  intro h
  apply ha
  rw [coeff a, h]
  simp

lemma frob : IsFrobenius ℚ B := by
  classical
  refine ⟨⟨⟨Finset.univ.image v, ?_⟩⟩, l, ?_, ?_⟩
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, span_top]
  · intro a ha
    obtain ⟨k, hk⟩ := Function.ne_iff.1 (u_ne a ha)
    have hφa : φb a = ∑ i, φb a e0 i • φ (w i) := by
      conv_lhs => rw [coeff a]
      simp [map_sum, φb_smul, v]
    have e : ∀ j, l (a * v j) = ∑ i, φb a e0 i * φ (w i) (Pi.single j 1) 8 := by
      intro j
      have hj : φb (v j) e0 = Pi.single j 1 := φw_e0 j
      change φb (a * v j) e0 8 = _
      rw [map_mul, Module.End.mul_apply, hj]
      conv_lhs => rw [hφa]
      simp
    fin_cases k
    · exact ⟨v 8, by rw [e]; simpa [Fin.sum_univ_succ, w, Xf, Yf, Pi.single_apply] using hk⟩
    · exact ⟨v 5, by rw [e]; simpa [Fin.sum_univ_succ, w, Xf, Yf, Pi.single_apply] using hk⟩
    · exact ⟨v 7, by rw [e]; simpa [Fin.sum_univ_succ, w, Xf, Yf, Pi.single_apply] using hk⟩
    · exact ⟨v 3, by rw [e]; simpa [Fin.sum_univ_succ, w, Xf, Yf, Pi.single_apply] using hk⟩
    · exact ⟨v 6, by rw [e]; simpa [Fin.sum_univ_succ, w, Xf, Yf, Pi.single_apply] using hk⟩
    · exact ⟨v 1, by rw [e]; simpa [Fin.sum_univ_succ, w, Xf, Yf, Pi.single_apply] using hk⟩
    · exact ⟨v 4, by rw [e]; simpa [Fin.sum_univ_succ, w, Xf, Yf, Pi.single_apply] using hk⟩
    · exact ⟨v 2, by rw [e]; simpa [Fin.sum_univ_succ, w, Xf, Yf, Pi.single_apply] using hk⟩
    · exact ⟨v 0, by rw [e]; simpa [Fin.sum_univ_succ, w, Xf, Yf, Pi.single_apply] using hk⟩
  · intro a ha
    obtain ⟨k, hk⟩ := Function.ne_iff.1 (u_ne a ha)
    have e : ∀ j, l (v j * a) = φ (w j) (φb a e0) 8 := fun j => by
      simp [l, v]
    fin_cases k
    · exact ⟨v 8, by rw [e]; simpa [w, Xf, Yf] using hk⟩
    · exact ⟨v 5, by rw [e]; simpa [w, Xf, Yf] using hk⟩
    · exact ⟨v 7, by rw [e]; simpa [w, Xf, Yf] using hk⟩
    · exact ⟨v 3, by rw [e]; simpa [w, Xf, Yf] using hk⟩
    · exact ⟨v 6, by rw [e]; simpa [w, Xf, Yf] using hk⟩
    · exact ⟨v 1, by rw [e]; simpa [w, Xf, Yf] using hk⟩
    · exact ⟨v 4, by rw [e]; simpa [w, Xf, Yf] using hk⟩
    · exact ⟨v 2, by rw [e]; simpa [w, Xf, Yf] using hk⟩
    · exact ⟨v 0, by rw [e]; simpa [w, Xf, Yf] using hk⟩

end OMA.P_mo_446769

open OMA.P_mo_446769 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446769.main) := by
  intro h
  exact h ℚ (-1) U (by norm_num) admissible frob
