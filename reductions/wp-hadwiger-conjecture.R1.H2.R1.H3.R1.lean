import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1

/-!
Reduction of `wp-hadwiger-conjecture.R1.H2.R1.H3` (`n ≥ 4`) by proving the parallelepiped
characterisation in all dimensions, affine invariance, covering monotonicity, and origin
normalisation.

We prove unconditionally for every `n ≥ 1`:
1. `CoveredBy K m` is monotone in `m` and invariant under affine automorphisms of `ℝ^n`.
2. Every parallelepiped in `ℝ^n` is covered by `2^n` smaller positive homothetic copies
   (explicitly with ratio `2/3` on the unit cube) and cannot be covered by `2^n - 1` such copies
   (no single copy of ratio `< 1` can contain two distinct vertices of `{0,1}^n`).
3. Every convex body `K` can be translated so `0 ∈ interior K`, and if `K` is centrally symmetric
   its centre of symmetry lies in `interior K`, normalising the symmetry to `K = -K`.

Hence the `n ≥ 4` conjecture reduces purely to showing `CoveredBy K (2^n - 1)` for
non-parallelepiped convex bodies with `0 ∈ interior K`, split into centrally symmetric (`H1`)
and non-centrally-symmetric (`H2`) bodies.
-/

namespace OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1

open OMA.S_wp_hadwiger_conjecture

private lemma coveredBy_mono {n m₁ m₂ : ℕ} {K : Set (Fin n → ℝ)}
    (hle : m₁ ≤ m₂) (hcov : CoveredBy K m₁) : CoveredBy K m₂ := by
  obtain ⟨s, v, hs, hsub⟩ := hcov
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · refine ⟨fun _ => (1 : ℝ) / 2, fun _ => 0, fun _ => by norm_num, ?_⟩
    intro x hx
    have hx' := hsub hx
    simp at hx'
  · let idx : Fin m₂ → Fin m₁ := fun i =>
      if h : i.val < m₁ then ⟨i.val, h⟩ else ⟨0, hm₁⟩
    refine ⟨fun i => s (idx i), fun i => v (idx i), fun i => hs (idx i), ?_⟩
    intro x hx
    obtain ⟨i, hxU⟩ := Set.mem_iUnion.mp (hsub hx)
    have hi : i.val < m₂ := lt_of_lt_of_le i.isLt hle
    refine Set.mem_iUnion.mpr ⟨⟨i.val, hi⟩, ?_⟩
    have hidx : idx ⟨i.val, hi⟩ = i := by
      simp [idx, i.isLt]
    simpa [hidx] using hxU

private lemma affineEquiv_apply_eq {n : ℕ} (f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (x : Fin n → ℝ) :
    f x = f.linear x + f 0 := by
  have h : x = x +ᵥ (0 : Fin n → ℝ) := (add_zero x).symm
  conv_lhs => rw [h, f.map_vadd]
  simp [vadd_eq_add]

private lemma coveredBy_affineEquiv_mp {n m : ℕ} (f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    {K : Set (Fin n → ℝ)} (hcov : CoveredBy K m) : CoveredBy (f '' K) m := by
  obtain ⟨s, v, hs, hsub⟩ := hcov
  refine ⟨s, fun i => f.linear (v i) + (1 - s i) • f 0, hs, ?_⟩
  rintro _ ⟨x, hxK, rfl⟩
  obtain ⟨i, y, hyK, rfl⟩ := Set.mem_iUnion.mp (hsub hxK)
  refine Set.mem_iUnion.mpr ⟨i, f y, ⟨y, hyK, rfl⟩, ?_⟩
  dsimp only
  rw [affineEquiv_apply_eq f y, affineEquiv_apply_eq f (s i • y + v i),
    f.linear.map_add, f.linear.map_smul]
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma coveredBy_affineEquiv {n m : ℕ} (f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (K : Set (Fin n → ℝ)) : CoveredBy (f '' K) m ↔ CoveredBy K m := by
  constructor
  · intro h
    have h' := coveredBy_affineEquiv_mp f.symm h
    rwa [← Set.image_comp, show (f.symm : (Fin n → ℝ) → (Fin n → ℝ)) ∘ f = id by
      ext x; simp, Set.image_id] at h'
  · exact coveredBy_affineEquiv_mp f

private lemma isParallelepiped_affineEquiv {n : ℕ} (f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (K : Set (Fin n → ℝ)) : IsParallelepiped (f '' K) ↔ IsParallelepiped K := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g.trans f.symm, ?_⟩
    have h := congrArg (fun S => f.symm '' S) hg
    simp only [← Set.image_comp] at h
    have hleft : (f.symm : (Fin n → ℝ) → (Fin n → ℝ)) ∘ f = id := by ext x; simp
    rw [hleft, Set.image_id] at h
    simpa [AffineEquiv.trans_apply] using h
  · rintro ⟨g, rfl⟩
    refine ⟨g.trans f, ?_⟩
    ext x
    simp [AffineEquiv.trans_apply]

private lemma unitCube_coveredBy (n : ℕ) :
    CoveredBy {x : Fin n → ℝ | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} (2 ^ n) := by
  classical
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
    simp
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun _ => (2 : ℝ) / 3, fun i j => if e i j then (1 : ℝ) / 3 else 0,
    fun _ => by norm_num, ?_⟩
  intro x hx
  let b : Fin n → Bool := fun j => decide ((1 : ℝ) / 2 ≤ x j)
  refine Set.mem_iUnion.mpr ⟨e.symm b, ?_⟩
  let y : Fin n → ℝ := fun j =>
    if (1 : ℝ) / 2 ≤ x j then (3 * x j - 1) / 2 else 3 * x j / 2
  refine ⟨y, ?_, ?_⟩
  · intro j
    have hxj := hx j
    dsimp [y]
    split_ifs with h
    · constructor <;> linarith [hxj.1, hxj.2]
    · constructor <;> linarith [hxj.1, hxj.2]
  · ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Equiv.apply_symm_apply, b, y,
      decide_eq_true_eq]
    split_ifs <;> ring

private lemma unitCube_not_coveredBy (n : ℕ) :
    ¬ CoveredBy {x : Fin n → ℝ | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} (2 ^ n - 1) := by
  classical
  rintro ⟨s, v, hs, hsub⟩
  let corner : (Fin n → Bool) → (Fin n → ℝ) := fun b j => if b j then 1 else 0
  have hmem : ∀ b : Fin n → Bool, corner b ∈ {x : Fin n → ℝ | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} := by
    intro b j
    dsimp [corner]
    split_ifs <;> norm_num
  have hex : ∀ b : Fin n → Bool, ∃ i : Fin (2 ^ n - 1),
      corner b ∈ (fun x => s i • x + v i) '' {x : Fin n → ℝ | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} := by
    intro b
    exact Set.mem_iUnion.mp (hsub (hmem b))
  let idx : (Fin n → Bool) → Fin (2 ^ n - 1) := fun b => Classical.choose (hex b)
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  have hlt : Fintype.card (Fin (2 ^ n - 1)) < Fintype.card (Fin n → Bool) := by
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    omega
  obtain ⟨b₁, b₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx hlt
  have hne_coord : ∃ j : Fin n, b₁ j ≠ b₂ j := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨j, hj⟩ := hne_coord
  obtain ⟨y₁, hy₁, hEq₁⟩ := Classical.choose_spec (hex b₁)
  obtain ⟨y₂, hy₂, hEq₂⟩ := Classical.choose_spec (hex b₂)
  change (fun x => s (idx b₁) • x + v (idx b₁)) y₁ = corner b₁ at hEq₁
  change (fun x => s (idx b₂) • x + v (idx b₂)) y₂ = corner b₂ at hEq₂
  rw [heq] at hEq₁
  have h1 := congrFun hEq₁ j
  have h2 := congrFun hEq₂ j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, corner] at h1 h2
  have hsi := hs (idx b₂)
  have hy₁j := hy₁ j
  have hy₂j := hy₂ j
  cases hb₁ : b₁ j <;> cases hb₂ : b₂ j
  · exact hj (hb₁.trans hb₂.symm)
  · simp [hb₁, hb₂] at h1 h2
    nlinarith [hy₁j.1, hy₁j.2, hy₂j.1, hy₂j.2, hsi.1, hsi.2]
  · simp [hb₁, hb₂] at h1 h2
    nlinarith [hy₁j.1, hy₁j.2, hy₂j.1, hy₂j.2, hsi.1, hsi.2]
  · exact hj (hb₁.trans hb₂.symm)

private lemma parallelepiped_exact {n : ℕ} {K : Set (Fin n → ℝ)}
    (hp : IsParallelepiped K) : CoveredBy K (2 ^ n) ∧ ¬ CoveredBy K (2 ^ n - 1) := by
  obtain ⟨f, rfl⟩ := hp
  rw [coveredBy_affineEquiv, coveredBy_affineEquiv]
  exact ⟨unitCube_coveredBy n, unitCube_not_coveredBy n⟩

private lemma center_mem_interior {n : ℕ} {K : Set (Fin n → ℝ)} (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) {c : Fin n → ℝ} (hsym : ∀ x, c + x ∈ K ↔ c - x ∈ K) :
    c ∈ interior K := by
  obtain ⟨p, hp⟩ := hi
  let refl : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := (Homeomorph.neg _).trans (Homeomorph.addLeft (2 • c))
  have hrefl_apply : ∀ x, refl x = 2 • c - x := by
    intro x
    simp [refl, sub_eq_add_neg]
  have hrefl_K : refl '' K = K := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hrefl_apply]
      have h1 : c + (w - c) ∈ K := by simpa [add_sub_cancel] using hw
      have h2 := (hsym (w - c)).mp h1
      have hEq : c - (w - c) = 2 • c - w := by
        ext j; simp [two_smul]; ring
      rwa [hEq] at h2
    · intro hz
      refine ⟨2 • c - z, ?_, ?_⟩
      · have h1 : c + (z - c) ∈ K := by simpa [add_sub_cancel] using hz
        have h2 := (hsym (z - c)).mp h1
        have hEq : c - (z - c) = 2 • c - z := by
          ext j; simp [two_smul]; ring
        rwa [hEq] at h2
      · rw [hrefl_apply]; ext j; simp [two_smul]
  have h2c : 2 • c - p ∈ interior K := by
    have hmem : refl p ∈ refl '' interior K := ⟨p, hp, rfl⟩
    rw [refl.image_interior, hrefl_K] at hmem
    simpa [hrefl_apply] using hmem
  have hcomb : ((1 : ℝ) / 2) • p + ((1 : ℝ) / 2) • (2 • c - p) = c := by
    ext j; simp [two_smul]; ring
  rw [← hcomb]
  exact hv.interior hp h2c (by norm_num) (by norm_num) (by norm_num)

/-- Centrally symmetric non-parallelepiped convex bodies in `ℝ^n` (`n ≥ 4`), centred at the
origin, can be covered by `2^n - 1` smaller positive homothetic copies. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ K : Set (Fin n → ℝ), IsCompact K → Convex ℝ K →
    (0 : Fin n → ℝ) ∈ interior K → (∀ x, x ∈ K ↔ -x ∈ K) →
    ¬ IsParallelepiped K → CoveredBy K (2 ^ n - 1)

/-- Non-centrally-symmetric non-parallelepiped convex bodies in `ℝ^n` (`n ≥ 4`), containing the
origin in their interior, can be covered by `2^n - 1` smaller positive homothetic copies. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ K : Set (Fin n → ℝ), IsCompact K → Convex ℝ K →
    (0 : Fin n → ℝ) ∈ interior K → (¬ ∃ c : Fin n → ℝ, ∀ x, c + x ∈ K ↔ c - x ∈ K) →
    ¬ IsParallelepiped K → CoveredBy K (2 ^ n - 1)

theorem main : H1 → H2 → OMA.R_wp_hadwiger_conjecture_R1_H2_R1.H3 := by
  intro hsym hnonsym n hn K hc hv hi
  by_cases hp : IsParallelepiped K
  · obtain ⟨hup, hlo⟩ := parallelepiped_exact hp
    exact ⟨hup, ⟨fun _ => hp, fun _ => hlo⟩⟩
  · have hcov_sub : CoveredBy K (2 ^ n - 1) := by
      by_cases hcs : ∃ c : Fin n → ℝ, ∀ x, c + x ∈ K ↔ c - x ∈ K
      · obtain ⟨c, hc_sym⟩ := hcs
        have hc_int : c ∈ interior K := center_mem_interior hv hi hc_sym
        let T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) := AffineEquiv.vaddConst ℝ (-c)
        let K' : Set (Fin n → ℝ) := T '' K
        have hT_apply : ∀ x, T x = x - c := by
          intro x; simp [T, vadd_eq_add, sub_eq_add_neg]
        have hcomp' : IsCompact K' := hc.image (continuous_id.sub continuous_const |>.congr (fun x => (hT_apply x).symm))
        have hconv' : Convex ℝ K' := hv.affine_image T.toAffineMap
        have h0' : (0 : Fin n → ℝ) ∈ interior K' := by
          let hT : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := Homeomorph.addRight (-c)
          have hEq : K' = hT '' K := by
            ext z; simp [K', hT, hT_apply, sub_eq_add_neg]
          rw [hEq, ← hT.image_interior]
          refine ⟨c, hc_int, ?_⟩
          simp [hT]
        have hsym' : ∀ x, x ∈ K' ↔ -x ∈ K' := by
          intro x
          constructor
          · rintro ⟨w, hw, hEq⟩
            rw [hT_apply] at hEq
            have hw' : w = c + x := by
              ext j; have := congrFun hEq j; simp at this ⊢; linarith
            subst hw'
            refine ⟨c - x, (hc_sym x).mp hw, ?_⟩
            rw [hT_apply]; ext j; simp
          · rintro ⟨w, hw, hEq⟩
            rw [hT_apply] at hEq
            have hw' : w = c - x := by
              ext j; have := congrFun hEq j; simp at this ⊢; linarith
            subst hw'
            refine ⟨c + x, (hc_sym x).mpr hw, ?_⟩
            rw [hT_apply]; ext j; simp
        have hnp' : ¬ IsParallelepiped K' := by
          rwa [isParallelepiped_affineEquiv]
        exact (coveredBy_affineEquiv T K).mp (hsym n hn K' hcomp' hconv' h0' hsym' hnp')
      · obtain ⟨p, hp_int⟩ := hi
        let T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) := AffineEquiv.vaddConst ℝ (-p)
        let K' : Set (Fin n → ℝ) := T '' K
        have hT_apply : ∀ x, T x = x - p := by
          intro x; simp [T, vadd_eq_add, sub_eq_add_neg]
        have hcomp' : IsCompact K' := hc.image (continuous_id.sub continuous_const |>.congr (fun x => (hT_apply x).symm))
        have hconv' : Convex ℝ K' := hv.affine_image T.toAffineMap
        have h0' : (0 : Fin n → ℝ) ∈ interior K' := by
          let hT : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := Homeomorph.addRight (-p)
          have hEq : K' = hT '' K := by
            ext z; simp [K', hT, hT_apply, sub_eq_add_neg]
          rw [hEq, ← hT.image_interior]
          refine ⟨p, hp_int, ?_⟩
          simp [hT]
        have hncs' : ¬ ∃ c : Fin n → ℝ, ∀ x, c + x ∈ K' ↔ c - x ∈ K' := by
          rintro ⟨c, hc'⟩
          apply hcs
          refine ⟨c + p, fun x => ?_⟩
          have h1 : (c + p) + x ∈ K ↔ c + x ∈ K' := by
            constructor
            · intro h; refine ⟨(c + p) + x, h, ?_⟩; rw [hT_apply]; ext j; simp; ring
            · rintro ⟨w, hw, hEq⟩
              rw [hT_apply] at hEq
              have : w = (c + p) + x := by ext j; have := congrFun hEq j; simp at this ⊢; linarith
              rwa [← this]
          have h2 : (c + p) - x ∈ K ↔ c - x ∈ K' := by
            constructor
            · intro h; refine ⟨(c + p) - x, h, ?_⟩; rw [hT_apply]; ext j; simp; ring
            · rintro ⟨w, hw, hEq⟩
              rw [hT_apply] at hEq
              have : w = (c + p) - x := by ext j; have := congrFun hEq j; simp at this ⊢; linarith
              rwa [← this]
          exact h1.trans ((hc' x).trans h2.symm)
        have hnp' : ¬ IsParallelepiped K' := by
          rwa [isParallelepiped_affineEquiv]
        exact (coveredBy_affineEquiv T K).mp (hnonsym n hn K' hcomp' hconv' h0' hncs' hnp')
    exact ⟨coveredBy_mono (Nat.sub_le _ _) hcov_sub,
      ⟨fun hnot => False.elim (hnot hcov_sub), fun hpar => False.elim (hp hpar)⟩⟩

end OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1
