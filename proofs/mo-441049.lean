import OMAStatements.S_mo_441049
import Mathlib

/-!
# MO 441049: an invariant associated to a compact group

AI-assisted (Claude). Credit @timlantin. Statement by @futurum-dev.
Source: MathOverflow question 441049.

Proof.
1. The compact group `ℕ → ℤˣ` (a countable power of `ℤ/2`) admits no injective
   homomorphism into the isometries of any Euclidean space; continuity is not used.
   By Mazur–Ulam every isometry is affine, and taking linear parts gives a
   multiplicative map into linear endomorphisms. It is still injective, because a
   translation that squares to the identity is the identity. Its image consists of
   pairwise commuting linear involutions, and a finite set of those in dimension `n`
   has at most `2 ^ n` elements (induction on `n`, splitting along the `±1`
   eigenspaces of a non-scalar member). The group is infinite, a contradiction.
2. `-1` is orthogonal, so left invariance of Haar measure gives `∫ = -∫`.
3. Every `quad A` lies in the span of the `X i * X j`. Conversely the two-element
   groups `{1, D}` (`D` diagonal with a single `-1`) and `{1, P}` (`P` a
   transposition matrix), together with `{1}`, give every `X i * X i` and then
   every `X i * X j`.
-/

namespace OMA.P441049

open OMA.S_mo_441049 MeasureTheory Matrix MvPolynomial

/-! ## Part 1: no compact-group action for `(ℤˣ)^ℕ` -/

/-- A finite set of pairwise commuting linear involutions of an `n`-dimensional real
vector space has at most `2 ^ n` elements. -/
theorem card_le_of_commuting_involutions (n : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = n → ∀ H : Finset (V →ₗ[ℝ] V),
      (∀ S ∈ H, S * S = 1) → (∀ S ∈ H, ∀ S' ∈ H, S * S' = S' * S) → H.card ≤ 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ hn H hinv hcomm
  classical
  by_cases hT : ∃ T ∈ H, T ≠ 1 ∧ T ≠ -1
  · obtain ⟨T, hTH, hT1, hTm1⟩ := hT
    have hTT : ∀ v, T (T v) = v := fun v => LinearMap.congr_fun (hinv T hTH) v
    have hTc : ∀ S ∈ H, ∀ v, T (S v) = S (T v) := fun S hS v =>
      LinearMap.congr_fun (hcomm T hTH S hS) v
    have hSS : ∀ S ∈ H, ∀ v, S (S v) = v := fun S hS v => LinearMap.congr_fun (hinv S hS) v
    have hSc : ∀ S ∈ H, ∀ S' ∈ H, ∀ v, S (S' v) = S' (S v) := fun S hS S' hS' v =>
      LinearMap.congr_fun (hcomm S hS S' hS') v
    set Vp : Submodule ℝ V := LinearMap.ker (T - 1) with hVp
    set Vm : Submodule ℝ V := LinearMap.ker (T + 1) with hVm
    have memp : ∀ v, v ∈ Vp ↔ T v = v := fun v => by
      rw [hVp, LinearMap.mem_ker]
      show T v - v = 0 ↔ _
      exact sub_eq_zero
    have memm : ∀ v, v ∈ Vm ↔ T v = -v := fun v => by
      rw [hVm, LinearMap.mem_ker]
      show T v + v = 0 ↔ _
      exact add_eq_zero_iff_eq_neg
    let Pp : V →ₗ[ℝ] Vp := LinearMap.codRestrict Vp ((1 / 2 : ℝ) • (1 + T)) (fun v =>
      (memp _).2 (by
        show T ((1 / 2 : ℝ) • (v + T v)) = (1 / 2 : ℝ) • (v + T v)
        rw [map_smul, map_add, hTT, add_comm]))
    let Pm : V →ₗ[ℝ] Vm := LinearMap.codRestrict Vm ((1 / 2 : ℝ) • (1 - T)) (fun v =>
      (memm _).2 (by
        show T ((1 / 2 : ℝ) • (v - T v)) = -((1 / 2 : ℝ) • (v - T v))
        rw [map_smul, map_sub, hTT, ← smul_neg, neg_sub]))
    have hdecomp : ∀ v, v = (Pp v : V) + (Pm v : V) := fun v => by
      show v = (1 / 2 : ℝ) • (v + T v) + (1 / 2 : ℝ) • (v - T v)
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ v, smul_smul]
      norm_num
    let rp : (V →ₗ[ℝ] V) → (Vp →ₗ[ℝ] Vp) := fun S => Pp ∘ₗ S ∘ₗ Vp.subtype
    let rm : (V →ₗ[ℝ] V) → (Vm →ₗ[ℝ] Vm) := fun S => Pm ∘ₗ S ∘ₗ Vm.subtype
    have rp_coe : ∀ S ∈ H, ∀ x : Vp, ((rp S x : Vp) : V) = S x := fun S hS x => by
      have hx := (memp x).1 x.2
      show (1 / 2 : ℝ) • (S (x : V) + T (S x)) = S x
      rw [hTc S hS, hx, ← two_smul ℝ (S (x : V)), smul_smul]
      norm_num
    have rm_coe : ∀ S ∈ H, ∀ x : Vm, ((rm S x : Vm) : V) = S x := fun S hS x => by
      have hx := (memm x).1 x.2
      show (1 / 2 : ℝ) • (S (x : V) - T (S x)) = S x
      rw [hTc S hS, hx, map_neg, sub_neg_eq_add, ← two_smul ℝ (S (x : V)), smul_smul]
      norm_num
    have hcompl : IsCompl Vp Vm := by
      constructor
      · rw [Submodule.disjoint_def]
        intro x hp hm
        rw [memp] at hp
        rw [memm] at hm
        have h2 : (2 : ℝ) • x = 0 := by
          rw [two_smul]
          nth_rewrite 1 [← hp]
          rw [hm]
          exact neg_add_cancel x
        exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
      · rw [codisjoint_iff, eq_top_iff]
        intro v _
        rw [hdecomp v]
        exact Submodule.add_mem_sup (Pp v).2 (Pm v).2
    have hfin := Submodule.finrank_add_eq_of_isCompl hcompl
    have hp_lt : Module.finrank ℝ Vp < n := by
      rw [← hn]
      apply Submodule.finrank_lt
      intro htop
      apply hT1
      refine LinearMap.ext fun v => ?_
      exact (memp v).1 (htop ▸ Submodule.mem_top)
    have hm_lt : Module.finrank ℝ Vm < n := by
      rw [← hn]
      apply Submodule.finrank_lt
      intro htop
      apply hTm1
      refine LinearMap.ext fun v => ?_
      exact (memm v).1 (htop ▸ Submodule.mem_top)
    have cp := ih _ hp_lt Vp rfl (H.image rp)
      (by
        intro S hS
        obtain ⟨S0, hS0, rfl⟩ := Finset.mem_image.1 hS
        refine LinearMap.ext fun x => Subtype.ext ?_
        show ((rp S0 (rp S0 x) : Vp) : V) = x
        rw [rp_coe S0 hS0, rp_coe S0 hS0, hSS S0 hS0])
      (by
        intro S hS S' hS'
        obtain ⟨S0, hS0, rfl⟩ := Finset.mem_image.1 hS
        obtain ⟨S1, hS1, rfl⟩ := Finset.mem_image.1 hS'
        refine LinearMap.ext fun x => Subtype.ext ?_
        show ((rp S0 (rp S1 x) : Vp) : V) = ((rp S1 (rp S0 x) : Vp) : V)
        rw [rp_coe S0 hS0, rp_coe S1 hS1, rp_coe S1 hS1, rp_coe S0 hS0, hSc S0 hS0 S1 hS1])
    have cm := ih _ hm_lt Vm rfl (H.image rm)
      (by
        intro S hS
        obtain ⟨S0, hS0, rfl⟩ := Finset.mem_image.1 hS
        refine LinearMap.ext fun x => Subtype.ext ?_
        show ((rm S0 (rm S0 x) : Vm) : V) = x
        rw [rm_coe S0 hS0, rm_coe S0 hS0, hSS S0 hS0])
      (by
        intro S hS S' hS'
        obtain ⟨S0, hS0, rfl⟩ := Finset.mem_image.1 hS
        obtain ⟨S1, hS1, rfl⟩ := Finset.mem_image.1 hS'
        refine LinearMap.ext fun x => Subtype.ext ?_
        show ((rm S0 (rm S1 x) : Vm) : V) = ((rm S1 (rm S0 x) : Vm) : V)
        rw [rm_coe S0 hS0, rm_coe S1 hS1, rm_coe S1 hS1, rm_coe S0 hS0, hSc S0 hS0 S1 hS1])
    have inj : ∀ S ∈ H, ∀ S' ∈ H, (rp S, rm S) = (rp S', rm S') → S = S' := by
      intro S hS S' hS' h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      refine LinearMap.ext fun v => ?_
      calc S v = S (Pp v : V) + S (Pm v : V) := by rw [← map_add, ← hdecomp v]
        _ = ((rp S (Pp v) : Vp) : V) + ((rm S (Pm v) : Vm) : V) := by
            rw [rp_coe S hS, rm_coe S hS]
        _ = ((rp S' (Pp v) : Vp) : V) + ((rm S' (Pm v) : Vm) : V) := by
            rw [show rp S = rp S' from h1, show rm S = rm S' from h2]
        _ = S' (Pp v : V) + S' (Pm v : V) := by rw [rp_coe S' hS', rm_coe S' hS']
        _ = S' v := by rw [← map_add, ← hdecomp v]
    calc H.card ≤ (H.image rp ×ˢ H.image rm).card :=
          Finset.card_le_card_of_injOn (fun S => (rp S, rm S))
            (fun S hS => Finset.mem_product.2
              ⟨Finset.mem_image_of_mem _ hS, Finset.mem_image_of_mem _ hS⟩)
            (fun S hS S' hS' h => inj S hS S' hS' h)
      _ = (H.image rp).card * (H.image rm).card := Finset.card_product _ _
      _ ≤ 2 ^ Module.finrank ℝ Vp * 2 ^ Module.finrank ℝ Vm := Nat.mul_le_mul cp cm
      _ = 2 ^ n := by rw [← pow_add, hfin, hn]
  · push Not at hT
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have : Subsingleton V := Module.finrank_zero_iff.1 hn
      have : H.card ≤ 1 := Finset.card_le_one.2 fun a _ b _ =>
        LinearMap.ext fun v => Subsingleton.elim _ _
      simpa using this
    · have hsub : H ⊆ {1, -1} := fun S hS => by
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : S = 1
        · exact Or.inl h1
        · exact Or.inr (hT S hS h1)
      calc H.card ≤ ({1, -1} : Finset (V →ₗ[ℝ] V)).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
        _ = 2 ^ 1 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hpos

/-- The counterexample group: a countable power of `ℤˣ ≅ ℤ/2`. -/
abbrev G := ℕ → ℤˣ

theorem no_action : ¬ admitsAction G := by
  intro h
  obtain ⟨n, ρ, hinj, -, -⟩ := h
  have hsq : ∀ g : G, g * g = 1 := fun g => funext fun i => Int.units_mul_self (g i)
  have key : ∀ g : G, ∃ L : Euclid n →ₗ[ℝ] Euclid n, ∀ v, ρ g v = L v + ρ g 0 := by
    intro g
    refine ⟨(ρ g).toRealAffineIsometryEquiv.linearIsometryEquiv.toLinearEquiv.toLinearMap,
      fun v => ?_⟩
    have := (ρ g).toRealAffineIsometryEquiv.map_vadd 0 v
    simpa using this
  choose Λ hΛ using key
  have hρmul : ∀ g h v, ρ (g * h) v = ρ g (ρ h v) := fun g h v => by rw [map_mul]; rfl
  have hρone : ∀ v, ρ 1 v = v := fun v => by rw [map_one]; rfl
  have hΛ' : ∀ g v, Λ g v = ρ g v - ρ g 0 := fun g v => eq_sub_of_add_eq (hΛ g v).symm
  have hd : ∀ g v w, ρ g v - ρ g w = Λ g (v - w) := fun g v w => by
    rw [hΛ g v, hΛ g w, map_sub]; abel
  have hmul : ∀ g h, Λ (g * h) = Λ g * Λ h := fun g h => LinearMap.ext fun v => by
    show Λ (g * h) v = Λ g (Λ h v)
    rw [hΛ' (g * h) v, hρmul, hρmul, hd, ← hΛ']
  have hone : Λ 1 = 1 := LinearMap.ext fun v => by
    show Λ 1 v = v
    rw [hΛ', hρone, hρone, sub_zero]
  have hker : ∀ k, Λ k = 1 → k = 1 := by
    intro k hk
    have hc : ρ k 0 + ρ k 0 = 0 := by
      have h1 : ρ k (ρ k 0) = 0 := by rw [← hρmul, hsq, hρone]
      have h2 := hΛ k (ρ k 0)
      rw [h1, hk] at h2
      exact h2.symm
    have h0 : ρ k 0 = 0 := by
      have h2 : (2 : ℝ) • ρ k 0 = 0 := by rw [two_smul]; exact hc
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    apply hinj
    refine IsometryEquiv.ext fun v => ?_
    rw [hΛ k v, hk, h0, hρone, add_zero]
    rfl
  have hinjΛ : Function.Injective Λ := by
    intro g h hgh
    have h1 : g * h = 1 := hker _ (by rw [hmul, hgh, ← hmul, hsq, hone])
    calc g = g * (h * h) := by rw [hsq, mul_one]
      _ = (g * h) * h := (mul_assoc _ _ _).symm
      _ = h := by rw [h1, one_mul]
  have hinf : Infinite G := by
    refine Infinite.of_injective (fun k : ℕ => (Function.update (1 : G) k (-1) : G)) ?_
    intro k l hkl
    by_contra hne
    have h1 : (Function.update (1 : G) k (-1) : G) k = (Function.update (1 : G) l (-1) : G) k :=
      congrFun hkl k
    rw [Function.update_self, Function.update_of_ne hne, Pi.one_apply] at h1
    exact absurd h1 (by decide)
  obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq G (2 ^ n + 1)
  classical
  have hcard := card_le_of_commuting_involutions n (Euclid n) (by simp) (F.image Λ)
    (by
      intro S hS
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hS
      rw [← hmul, hsq, hone])
    (by
      intro S hS S' hS'
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hS
      obtain ⟨g', -, rfl⟩ := Finset.mem_image.1 hS'
      rw [← hmul, ← hmul, mul_comm])
  rw [Finset.card_image_of_injective _ hinjΛ, hF] at hcard
  exact Nat.not_succ_le_self _ hcard

/-! ## Part 2: the full orthogonal group averages to zero -/

theorem avg_zero (n : ℕ) :
    letI := borel (Matrix.orthogonalGroup (Fin n) ℝ)
    ∀ (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)), μ.IsHaarMeasure →
      ∀ x : Fin n → ℝ,
        (∫ g : Matrix.orthogonalGroup (Fin n) ℝ, x ⬝ᵥ ((g : Mat n) *ᵥ x) ∂μ) = 0 := by
  let : MeasurableSpace (Matrix.orthogonalGroup (Fin n) ℝ) := borel _
  have : BorelSpace (Matrix.orthogonalGroup (Fin n) ℝ) := ⟨rfl⟩
  intro μ hμ x
  have := hμ
  let m : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨-1, by simp [Matrix.mem_orthogonalGroup_iff]⟩
  have h1 := integral_mul_left_eq_self (μ := μ)
    (fun g : Matrix.orthogonalGroup (Fin n) ℝ => x ⬝ᵥ ((g : Mat n) *ᵥ x)) m
  have h2 : ∀ g : Matrix.orthogonalGroup (Fin n) ℝ,
      x ⬝ᵥ (((m * g : Matrix.orthogonalGroup (Fin n) ℝ) : Mat n) *ᵥ x)
        = -(x ⬝ᵥ ((g : Mat n) *ᵥ x)) := by
    intro g
    show x ⬝ᵥ (((-1 : Mat n) * (g : Mat n)) *ᵥ x) = _
    rw [neg_mul, one_mul, Matrix.neg_mulVec, dotProduct_neg]
  simp_rw [h2, integral_neg] at h1
  linarith

/-! ## Part 3: the ideal generated by finite-subgroup averages -/

theorem quad_mem_span {n : ℕ} (A : Mat n) :
    quad A ∈ Ideal.span {p : Poly n | ∃ i j : Fin n, p = X i * X j} := by
  unfold quad
  exact Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ =>
    Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, j, rfl⟩)

theorem quad_one_mem (n : ℕ) : quad (1 : Mat n) ∈ finiteIdeal n := by
  classical
  refine Ideal.subset_span ⟨{1}, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp

theorem quad_invol_mem {n : ℕ} (M : Mat n) (hM : M * M = 1) (hMt : Mᵀ = M) (hne : M ≠ 1) :
    quad M ∈ finiteIdeal n := by
  classical
  have hp : C ((2 : ℝ)⁻¹) * (quad 1 + quad M) ∈ finiteIdeal n := by
    refine Ideal.subset_span ⟨{1, M}, ?_, ?_, ?_, ?_⟩
    · simp
    · intro A hA
      rw [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      · simp
      · rw [hMt, hM]
    · intro A hA B hB
      rw [Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> simp [hM]
    · rw [Finset.card_pair (Ne.symm hne), Finset.sum_pair (Ne.symm hne)]
      norm_num
  have hc : (C (2 : ℝ) : Poly n) * C ((2 : ℝ)⁻¹) = 1 := by
    rw [← C_mul]; norm_num
  have e : quad M = C (2 : ℝ) * (C ((2 : ℝ)⁻¹) * (quad 1 + quad M)) - quad 1 := by
    linear_combination (-(quad 1 + quad M)) * hc
  rw [e]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hp) (quad_one_mem n)

theorem quad_diagonal {n : ℕ} (d : Fin n → ℝ) :
    quad (Matrix.diagonal d) = ∑ a, C (d a) * (X a * X a) := by
  unfold quad
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [Matrix.diagonal_apply_eq]
  · intro b _ hb
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hb)]
    simp
  · simp

theorem half_two (n : ℕ) : (C ((2 : ℝ)⁻¹) : Poly n) * 2 = 1 := by
  have : (2 : Poly n) = C 2 := (map_ofNat C 2).symm
  rw [this, ← C_mul]; norm_num

theorem sq_mem {n : ℕ} (i : Fin n) : (X i * X i : Poly n) ∈ finiteIdeal n := by
  set d : Fin n → ℝ := fun k => if k = i then -1 else 1 with hd
  have hE : quad (Matrix.diagonal d) ∈ finiteIdeal n := by
    apply quad_invol_mem
    · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext k
      simp only [hd]
      split_ifs <;> norm_num
    · exact Matrix.diagonal_transpose d
    · intro h
      have := congrFun (congrFun h i) i
      simp [hd] at this
      norm_num at this
  have e : (X i * X i : Poly n) = C ((2 : ℝ)⁻¹) * (quad 1 - quad (Matrix.diagonal d)) := by
    rw [← Matrix.diagonal_one, quad_diagonal, quad_diagonal, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i]
    · simp only [hd, if_true, C_neg, C_1]
      linear_combination (-(X i * X i)) * half_two n
    · intro b _ hb
      simp [hd, hb]
    · simp
  rw [e]
  exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (quad_one_mem n) hE)

theorem cross_mem {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (X i * X j : Poly n) ∈ finiteIdeal n := by
  classical
  set T : Mat n := Matrix.of fun a b => if Equiv.swap i j a = b then (1 : ℝ) else 0 with hT
  have hTapp : ∀ a b, T a b = if Equiv.swap i j a = b then (1 : ℝ) else 0 := fun a b => rfl
  have hTq : quad T ∈ finiteIdeal n := by
    apply quad_invol_mem
    · ext a b
      rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap i j a)]
      · rw [hTapp, hTapp, if_pos rfl, Equiv.swap_apply_self, Matrix.one_apply, one_mul]
      · intro c _ hc
        rw [hTapp, if_neg (Ne.symm hc), zero_mul]
      · simp
    · ext a b
      rw [Matrix.transpose_apply, hTapp, hTapp]
      have : Equiv.swap i j b = a ↔ Equiv.swap i j a = b :=
        ⟨fun h => by rw [← h, Equiv.swap_apply_self], fun h => by rw [← h, Equiv.swap_apply_self]⟩
      simp only [this]
    · intro h
      have := congrFun (congrFun h i) i
      rw [hTapp, Equiv.swap_apply_left, if_neg (Ne.symm hij), Matrix.one_apply_eq] at this
      exact zero_ne_one this
  have hq : quad T = ∑ a, (X a * X (Equiv.swap i j a) : Poly n) := by
    unfold quad
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (Equiv.swap i j a)]
    · rw [hTapp, if_pos rfl, C_1, one_mul]
    · intro b _ hb
      rw [hTapp, if_neg (Ne.symm hb), C_0, zero_mul]
    · simp
  set R : Poly n := ∑ a ∈ (Finset.univ.erase i).erase j, X a * X (Equiv.swap i j a) with hR
  have hRmem : R ∈ finiteIdeal n := by
    refine Ideal.sum_mem _ fun a ha => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at ha
    rw [Equiv.swap_apply_of_ne_of_ne ha.2.1 ha.1]
    exact sq_mem a
  have hsum : quad T = X i * X j + (X j * X i + R) := by
    rw [hq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩),
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  have e : (X i * X j : Poly n) = C ((2 : ℝ)⁻¹) * (quad T - R) := by
    rw [hsum]
    linear_combination (-(X i * X j)) * half_two n
  rw [e]
  exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ hTq hRmem)

theorem ideal_eq (n : ℕ) :
    finiteIdeal n = Ideal.span {p : Poly n | ∃ i j : Fin n, p = X i * X j} := by
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro p ⟨s, -, -, -, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun A _ => quad_mem_span A)
  · refine Ideal.span_le.2 ?_
    rintro p ⟨i, j, rfl⟩
    by_cases hij : i = j
    · subst hij
      exact sq_mem i
    · exact cross_mem i j hij

end OMA.P441049

theorem OMA.solution : type_of% @OMA.S_mo_441049.main :=
  ⟨fun h => OMA.P441049.no_action (h OMA.P441049.G),
    fun n μ hμ _ x => OMA.P441049.avg_zero n μ hμ x, OMA.P441049.ideal_eq⟩
