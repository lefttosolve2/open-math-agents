import OMAStatements.S_mo_383616

/-!
Disproof for `mo-383616`.

Take `E = ℝ` and the three affine reflections `r₀(x) = -x`, `r₁(x) = 2 - x`,
and `r₂(x) = 2√2 - x`. Every element of `W = Subgroup.closure {r₀, r₁, r₂}` is either
a translation `x ↦ x + t` or a reflection `x ↦ t - x`.
Suppose `W` is a Coxeter group with Coxeter system `(B, M, cs)`:
1. Every Coxeter generator `cs.simple i` has `cs.simple i ^ 2 = 1` and `cs.simple i ≠ 1`,
   so it must be a reflection `x ↦ t_i - x`.
2. Whenever `cs.simple i ≠ cs.simple j`, their product is a nonzero translation, hence has
   infinite order, forcing `M.M i j = 0`.
3. If `Set.range cs.simple` contains three distinct reflections `s₁, s₂, s₃`, then mapping
   them to `(0 1)`, `(1 2)`, `(2 3)` in `Equiv.Perm (Fin 4)` (and all other generators to `1`)
   satisfies `M.IsLiftable`, giving a group hom `φ : W →* Equiv.Perm (Fin 4)`.
   In `W`, `s₁ * s₂` and `s₁ * s₃` are translations and hence commute, whereas
   `φ (s₁ * s₂)` and `φ (s₁ * s₃)` do not commute in `Equiv.Perm (Fin 4)`, contradiction.
4. Otherwise `Set.range cs.simple` has at most two elements `{s₁, s₂}` (with reflections
   `x ↦ t₁ - x` and `x ↦ t₂ - x`). By `cs.simple_induction`, every translation in `W` has
   shift `k * (t₁ - t₂)` for some `k : ℤ`. Applying this to `r₁ * r₀` (shift `2`) and
   `r₂ * r₀` (shift `2√2`) implies `√2 ∈ ℚ`, contradicting `irrational_sqrt_two`.
-/

namespace OMA_mo_383616

open OMA.S_mo_383616

private def refl (c : ℝ) : Equiv.Perm ℝ where
  toFun x := 2 * c - x
  invFun x := 2 * c - x
  left_inv x := by ring
  right_inv x := by ring

private lemma refl_isPlaneReflection (c : ℝ) : IsPlaneReflection ℝ (refl c) := by
  refine ⟨1, c, by simp, fun x => ?_⟩
  simp only [refl, Equiv.coe_fn_mk, RCLike.inner_apply, conj_trivial, mul_one, smul_eq_mul]
  ring

private def S : Set (Equiv.Perm ℝ) := {refl 0, refl 1, refl (Real.sqrt 2)}

private abbrev W : Subgroup (Equiv.Perm ℝ) := Subgroup.closure S

private lemma S_isPlaneReflection : ∀ r ∈ S, IsPlaneReflection ℝ r := by
  intro r hr
  rcases hr with rfl | rfl | rfl
  · exact refl_isPlaneReflection 0
  · exact refl_isPlaneReflection 1
  · exact refl_isPlaneReflection (Real.sqrt 2)

private lemma mem_W_form (w : W) :
    (∃ t : ℝ, ∀ x : ℝ, (w : Equiv.Perm ℝ) x = x + t) ∨
    (∃ t : ℝ, ∀ x : ℝ, (w : Equiv.Perm ℝ) x = t - x) := by
  rcases w with ⟨g, hg⟩
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    right
    rcases hg with rfl | rfl | rfl
    · exact ⟨0, fun x => by simp [refl]⟩
    · exact ⟨2, fun x => by simp [refl]⟩
    · exact ⟨2 * Real.sqrt 2, fun x => by simp [refl]⟩
  | one =>
    left; exact ⟨0, fun x => by simp⟩
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨t₁, h₁⟩ | ⟨t₁, h₁⟩ <;> rcases ih₂ with ⟨t₂, h₂⟩ | ⟨t₂, h₂⟩
    · left; exact ⟨t₁ + t₂, fun x => by simp [Equiv.Perm.mul_apply, h₁, h₂]; ring⟩
    · right; exact ⟨t₁ + t₂, fun x => by simp [Equiv.Perm.mul_apply, h₁, h₂]; ring⟩
    · right; exact ⟨t₁ - t₂, fun x => by simp [Equiv.Perm.mul_apply, h₁, h₂]; ring⟩
    · left; exact ⟨t₁ - t₂, fun x => by simp [Equiv.Perm.mul_apply, h₁, h₂]; ring⟩
  | inv g _ ih =>
    rcases ih with ⟨t, h⟩ | ⟨t, h⟩
    · left
      refine ⟨-t, fun x => ?_⟩
      have hgx : g (g⁻¹ x) = x := by change (g * g⁻¹) x = x; simp
      have h1 : g (g⁻¹ x) = g⁻¹ x + t := h (g⁻¹ x)
      linarith
    · right
      refine ⟨t, fun x => ?_⟩
      have hgx : g (g⁻¹ x) = x := by change (g * g⁻¹) x = x; simp
      have h1 : g (g⁻¹ x) = t - g⁻¹ x := h (g⁻¹ x)
      linarith

private lemma involution_is_refl (w : W) (hsq : w ^ 2 = 1) (hne : w ≠ 1) :
    ∃ t : ℝ, ∀ x : ℝ, (w : Equiv.Perm ℝ) x = t - x := by
  rcases mem_W_form w with ⟨t, ht⟩ | ⟨t, ht⟩
  · exfalso
    have h0 : ((w ^ 2 : W) : Equiv.Perm ℝ) 0 = 0 := by rw [hsq]; rfl
    have h2 : ((w ^ 2 : W) : Equiv.Perm ℝ) 0 = 2 * t := by
      rw [sq]
      change ((w : Equiv.Perm ℝ) * (w : Equiv.Perm ℝ)) 0 = 2 * t
      simp only [Equiv.Perm.mul_apply, ht]
      ring
    have ht0 : t = 0 := by linarith
    apply hne
    apply Subtype.ext
    ext x
    simp [ht, ht0]
  · exact ⟨t, ht⟩

private lemma trans_pow (g : Equiv.Perm ℝ) (t : ℝ) (hg : ∀ x, g x = x + t) :
    ∀ n : ℕ, ∀ x : ℝ, (g ^ n) x = x + (n : ℝ) * t
  | 0, x => by simp
  | n + 1, x => by
    rw [pow_succ, Equiv.Perm.mul_apply, trans_pow g t hg n, hg]
    push_cast
    ring

private lemma simple_ne_one {B : Type} {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i : B) :
    cs.simple i ≠ 1 := by
  let f : B → Multiplicative (ZMod 2) := fun _ => Multiplicative.ofAdd 1
  have hf : M.IsLiftable f := by
    intro a b
    have h1 : f a * f b = 1 := by
      dsimp [f]
      rw [← ofAdd_add]
      change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
      congr 1
    rw [h1, one_pow]
  let φ : W →* Multiplicative (ZMod 2) := cs.lift ⟨f, hf⟩
  have hφ : φ (cs.simple i) = Multiplicative.ofAdd 1 := by
    have := congrFun (congrArg Subtype.val (cs.lift.symm_apply_apply ⟨f, hf⟩)) i
    exact this
  intro h1
  rw [h1, map_one] at hφ
  have : (0 : ZMod 2) = 1 := Multiplicative.ofAdd.injective hφ
  revert this; decide

private lemma M_eq_zero_of_simple_ne {B : Type} {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {i j : B} (hne : cs.simple i ≠ cs.simple j) : M.M i j = 0 := by
  rcases involution_is_refl (cs.simple i) (cs.simple_sq i) (simple_ne_one cs i) with ⟨t₁, ht₁⟩
  rcases involution_is_refl (cs.simple j) (cs.simple_sq j) (simple_ne_one cs j) with ⟨t₂, ht₂⟩
  have htne : t₁ ≠ t₂ := by
    intro heq
    apply hne
    apply Subtype.ext
    ext x
    rw [ht₁, ht₂, heq]
  have hprod : ∀ x : ℝ, ((cs.simple i * cs.simple j : W) : Equiv.Perm ℝ) x = x + (t₁ - t₂) := by
    intro x
    change (cs.simple i : Equiv.Perm ℝ) ((cs.simple j : Equiv.Perm ℝ) x) = x + (t₁ - t₂)
    rw [ht₂, ht₁]
    ring
  have hpow1 : (cs.simple i * cs.simple j) ^ M.M i j = 1 := cs.simple_mul_simple_pow i j
  have h0 : (((cs.simple i * cs.simple j) ^ M.M i j : W) : Equiv.Perm ℝ) 0 = 0 := by
    rw [hpow1]; rfl
  have h1 : (((cs.simple i * cs.simple j) ^ M.M i j : W) : Equiv.Perm ℝ) 0 =
      0 + (M.M i j : ℝ) * (t₁ - t₂) := by
    rw [Subgroup.coe_pow]
    exact trans_pow _ (t₁ - t₂) hprod (M.M i j) 0
  have hmul0 : (M.M i j : ℝ) * (t₁ - t₂) = 0 := by linarith
  have hM0 : (M.M i j : ℝ) = 0 := (mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr htne)
  exact Nat.cast_eq_zero.mp hM0

private lemma not_three_simples {B : Type} {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (i₁ i₂ i₃ : B)
    (h12 : cs.simple i₁ ≠ cs.simple i₂)
    (h13 : cs.simple i₁ ≠ cs.simple i₃)
    (h23 : cs.simple i₂ ≠ cs.simple i₃) : False := by
  classical
  let s₁ := cs.simple i₁
  let s₂ := cs.simple i₂
  let s₃ := cs.simple i₃
  let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let σ₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let σ₃ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let f : B → Equiv.Perm (Fin 4) := fun i =>
    if cs.simple i = s₁ then σ₁
    else if cs.simple i = s₂ then σ₂
    else if cs.simple i = s₃ then σ₃
    else 1
  have hfsq : ∀ i : B, f i * f i = 1 := by
    intro i
    dsimp only [f]
    split_ifs <;> simp [σ₁, σ₂, σ₃]
  have hf : M.IsLiftable f := by
    intro a b
    by_cases hab : cs.simple a = cs.simple b
    · have hfab : f a = f b := by simp [f, hab]
      rw [hfab, hfsq b, one_pow]
    · rw [M_eq_zero_of_simple_ne cs hab, pow_zero]
  let φ : W →* Equiv.Perm (Fin 4) := cs.lift ⟨f, hf⟩
  have hφ : ∀ i : B, φ (cs.simple i) = f i := fun i =>
    congrFun (congrArg Subtype.val (cs.lift.symm_apply_apply ⟨f, hf⟩)) i
  have hφ1 : φ s₁ = σ₁ := by rw [hφ i₁]; simp [f, s₁]
  have hφ2 : φ s₂ = σ₂ := by rw [hφ i₂]; simp [f, s₁, s₂, h12.symm]
  have hφ3 : φ s₃ = σ₃ := by rw [hφ i₃]; simp [f, s₁, s₂, s₃, h13.symm, h23.symm]
  -- In W, s₁ * s₂ and s₁ * s₃ are both translations, so they commute!
  rcases involution_is_refl s₁ (cs.simple_sq i₁) (simple_ne_one cs i₁) with ⟨t₁, ht₁⟩
  rcases involution_is_refl s₂ (cs.simple_sq i₂) (simple_ne_one cs i₂) with ⟨t₂, ht₂⟩
  rcases involution_is_refl s₃ (cs.simple_sq i₃) (simple_ne_one cs i₃) with ⟨t₃, ht₃⟩
  have hcomm : (s₁ * s₂) * (s₁ * s₃) = (s₁ * s₃) * (s₁ * s₂) := by
    apply Subtype.ext
    ext x
    change (s₁ : Equiv.Perm ℝ) ((s₂ : Equiv.Perm ℝ) ((s₁ : Equiv.Perm ℝ) ((s₃ : Equiv.Perm ℝ) x))) =
      (s₁ : Equiv.Perm ℝ) ((s₃ : Equiv.Perm ℝ) ((s₁ : Equiv.Perm ℝ) ((s₂ : Equiv.Perm ℝ) x)))
    simp only [ht₁, ht₂, ht₃]
    ring
  have hcomm_φ := congrArg φ hcomm
  simp only [map_mul, hφ1, hφ2, hφ3] at hcomm_φ
  have hne_perm : (σ₁ * σ₂) * (σ₁ * σ₃) ≠ (σ₁ * σ₃) * (σ₁ * σ₂) := by
    decide
  exact hne_perm hcomm_φ

end OMA_mo_383616

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383616.main) := by
  intro hmain
  have hcox : IsCoxeterGroup OMA_mo_383616.W :=
    hmain ℝ OMA_mo_383616.S OMA_mo_383616.S_isPlaneReflection
  rcases hcox.nonempty_system with ⟨B, M, ⟨cs⟩⟩
  -- Every translation shift in W lies in ℤ · d for some single d : ℝ!
  have htwo : ∃ t₁ t₂ : ℝ, ∀ i : B,
      (∀ x : ℝ, (cs.simple i : Equiv.Perm ℝ) x = t₁ - x) ∨
      (∀ x : ℝ, (cs.simple i : Equiv.Perm ℝ) x = t₂ - x) := by
    by_cases hne1 : ∃ i₁ : B, True
    · rcases hne1 with ⟨i₁, _⟩
      rcases OMA_mo_383616.involution_is_refl (cs.simple i₁) (cs.simple_sq i₁)
        (OMA_mo_383616.simple_ne_one cs i₁) with ⟨t₁, ht₁⟩
      by_cases hne2 : ∃ i₂ : B, cs.simple i₂ ≠ cs.simple i₁
      · rcases hne2 with ⟨i₂, h12⟩
        rcases OMA_mo_383616.involution_is_refl (cs.simple i₂) (cs.simple_sq i₂)
          (OMA_mo_383616.simple_ne_one cs i₂) with ⟨t₂, ht₂⟩
        refine ⟨t₁, t₂, fun i => ?_⟩
        by_cases hi1 : cs.simple i = cs.simple i₁
        · left; intro x; rw [hi1]; exact ht₁ x
        · by_cases hi2 : cs.simple i = cs.simple i₂
          · right; intro x; rw [hi2]; exact ht₂ x
          · exact False.elim (OMA_mo_383616.not_three_simples cs i₁ i₂ i h12.symm (Ne.symm hi1) (Ne.symm hi2))
      · push_neg at hne2
        refine ⟨t₁, t₁, fun i => Or.inl fun x => ?_⟩
        rw [hne2 i]; exact ht₁ x
    · push_neg at hne1
      exact ⟨0, 0, fun i => False.elim (hne1 i)⟩
  rcases htwo with ⟨t₁, t₂, hgens⟩
  let d : ℝ := t₁ - t₂
  -- By simple_induction, every element of W is either x ↦ x + k*d or x ↦ t₁ + k*d - x
  have hstruct : ∀ w : OMA_mo_383616.W,
      (∃ k : ℤ, ∀ x : ℝ, (w : Equiv.Perm ℝ) x = x + (k : ℝ) * d) ∨
      (∃ k : ℤ, ∀ x : ℝ, (w : Equiv.Perm ℝ) x = t₁ + (k : ℝ) * d - x) := by
    intro w
    refine cs.simple_induction
      (p := fun w =>
        (∃ k : ℤ, ∀ x : ℝ, (w : Equiv.Perm ℝ) x = x + (k : ℝ) * d) ∨
        (∃ k : ℤ, ∀ x : ℝ, (w : Equiv.Perm ℝ) x = t₁ + (k : ℝ) * d - x))
      w ?_ ?_ ?_
    · intro i
      rcases hgens i with h1 | h2
      · right; exact ⟨0, fun x => by simp [h1]⟩
      · right; exact ⟨-1, fun x => by simp [h2, d]⟩
    · left; exact ⟨0, fun x => by simp⟩
    · intro u v ihu ihv
      rcases ihu with ⟨k₁, h₁⟩ | ⟨k₁, h₁⟩ <;> rcases ihv with ⟨k₂, h₂⟩ | ⟨k₂, h₂⟩
      · left; exact ⟨k₁ + k₂, fun x => by change (u : Equiv.Perm ℝ) ((v : Equiv.Perm ℝ) x) = _; rw [h₂, h₁]; push_cast; ring⟩
      · right; exact ⟨k₁ + k₂, fun x => by change (u : Equiv.Perm ℝ) ((v : Equiv.Perm ℝ) x) = _; rw [h₂, h₁]; push_cast; ring⟩
      · right; exact ⟨k₁ - k₂, fun x => by change (u : Equiv.Perm ℝ) ((v : Equiv.Perm ℝ) x) = _; rw [h₂, h₁]; push_cast; ring⟩
      · left; exact ⟨k₁ - k₂, fun x => by change (u : Equiv.Perm ℝ) ((v : Equiv.Perm ℝ) x) = _; rw [h₂, h₁]; push_cast; ring⟩
  -- Apply hstruct to r₁ * r₀ (x ↦ x + 2) and r₂ * r₀ (x ↦ x + 2√2)
  have hr0 : OMA_mo_383616.refl 0 ∈ OMA_mo_383616.W := Subgroup.subset_closure (by simp [OMA_mo_383616.S])
  have hr1 : OMA_mo_383616.refl 1 ∈ OMA_mo_383616.W := Subgroup.subset_closure (by simp [OMA_mo_383616.S])
  have hr2 : OMA_mo_383616.refl (Real.sqrt 2) ∈ OMA_mo_383616.W := Subgroup.subset_closure (by simp [OMA_mo_383616.S])
  let w₁ : OMA_mo_383616.W := ⟨OMA_mo_383616.refl 1 * OMA_mo_383616.refl 0, OMA_mo_383616.W.mul_mem hr1 hr0⟩
  let w₂ : OMA_mo_383616.W := ⟨OMA_mo_383616.refl (Real.sqrt 2) * OMA_mo_383616.refl 0, OMA_mo_383616.W.mul_mem hr2 hr0⟩
  have hw1_eval : ∀ x : ℝ, (w₁ : Equiv.Perm ℝ) x = x + 2 := fun x => by
    simp [w₁, OMA_mo_383616.refl]; ring
  have hw2_eval : ∀ x : ℝ, (w₂ : Equiv.Perm ℝ) x = x + 2 * Real.sqrt 2 := fun x => by
    simp [w₂, OMA_mo_383616.refl]; ring
  have get_int : ∀ (w : OMA_mo_383616.W) (a : ℝ), (∀ x : ℝ, (w : Equiv.Perm ℝ) x = x + a) →
      ∃ k : ℤ, a = (k : ℝ) * d := by
    intro w a hwa
    rcases hstruct w with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k, ?_⟩
      have := (hwa 0).symm.trans (hk 0)
      linarith
    · exfalso
      have h0 := (hwa 0).symm.trans (hk 0)
      have h1 := (hwa 1).symm.trans (hk 1)
      linarith
  rcases get_int w₁ 2 hw1_eval with ⟨k₁, hk₁⟩
  rcases get_int w₂ (2 * Real.sqrt 2) hw2_eval with ⟨k₂, hk₂⟩
  have hk1_ne : (k₁ : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hk₁; linarith
  have hd_ne : d ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hk₁; linarith
  have hrat : Real.sqrt 2 = ((k₂ : ℚ) / (k₁ : ℚ) : ℚ) := by
    push_cast
    have : (2 : ℝ) * Real.sqrt 2 * (k₁ : ℝ) = 2 * (k₂ : ℝ) := by
      have : (2 * Real.sqrt 2) * ((k₁ : ℝ) * d) = 2 * ((k₂ : ℝ) * d) := by
        rw [← hk₁, ← hk₂]; ring
      have hmul : ((2 : ℝ) * Real.sqrt 2 * (k₁ : ℝ) - 2 * (k₂ : ℝ)) * d = 0 := by linarith
      have := (mul_eq_zero.mp hmul).resolve_right hd_ne
      linarith
    field_simp [hk1_ne]
    linarith
  exact irrational_sqrt_two ⟨(k₂ : ℚ) / (k₁ : ℚ), hrat.symm⟩
