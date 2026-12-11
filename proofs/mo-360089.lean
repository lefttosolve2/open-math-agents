import OMAStatements.S_mo_360089

namespace OMA.P_mo_360089

open OMA.S_mo_360089

/-! ### Part 1: Genus-$g$ Pants Count and Divisibility Obstruction -/

private lemma part1_euler_and_divisibility :
    (∀ g : ℕ, 2 ≤ g → 3 * (2 * g - 2) = 2 * (3 * g - 3)) ∧
    (3 ∣ 48) ∧ (6 ∣ 168) ∧ ¬ (9 ∣ 120) ∧ ¬ (9 ∣ 240) := by
  refine ⟨fun g hg => by omega, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ### Part 2 & Part 3: Hyperbolic Lengths and Right-Angled Hexagon Seam Law -/

private lemma hypCosh_arccosh {x : ℝ} (hx : 1 ≤ x) :
    hypCosh (arccosh x) = x := by
  have hxsq : 0 ≤ x ^ 2 - 1 := by nlinarith
  set s : ℝ := Real.sqrt (x ^ 2 - 1)
  have hssq : s ^ 2 = x ^ 2 - 1 := Real.sq_sqrt hxsq
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have ht_pos : 0 < x + s := by linarith
  have hprod : (x + s) * (x - s) = 1 := by nlinarith
  have hinv : (x + s)⁻¹ = x - s := by
    have hne : x + s ≠ 0 := ne_of_gt ht_pos
    field_simp [hne]
    linarith
  unfold hypCosh arccosh
  rw [Real.exp_neg, Real.exp_log ht_pos, hinv]
  ring

private lemma arccosh_pos {x : ℝ} (hx : 1 < x) : 0 < arccosh x := by
  unfold arccosh
  apply Real.log_pos
  have hs_nn : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
  linarith

private lemma arccosh_lt_arccosh {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) :
    arccosh x < arccosh y := by
  unfold arccosh
  have hxsq : 0 ≤ x ^ 2 - 1 := by nlinarith
  have hlt : x ^ 2 - 1 < y ^ 2 - 1 := by nlinarith
  have hs_lt : Real.sqrt (x ^ 2 - 1) < Real.sqrt (y ^ 2 - 1) :=
    Real.sqrt_lt_sqrt hxsq hlt
  have hpos : 0 < x + Real.sqrt (x ^ 2 - 1) := by
    linarith [Real.sqrt_nonneg (x ^ 2 - 1)]
  exact Real.log_lt_log hpos (by linarith)

private lemma part2_hyperbolic_lengths :
    0 < bolzaSystole ∧
    bolzaSystole < bringLen1 ∧
    bringLen1 < bringLen2 ∧
    bringLen2 < bringLen3 ∧
    hypCosh (bolzaSystole / 2) = 1 + Real.sqrt 2 ∧
    hypCosh (bringLen1 / 2) = (9 + 5 * Real.sqrt 5) / 4 ∧
    hypCosh (bringLen2 / 2) = (11 + 5 * Real.sqrt 5) / 4 ∧
    hypCosh (bringLen3 / 2) = (26 + 10 * Real.sqrt 5) / 4 ∧
    6 * bringLen1 + 3 * bringLen2 < 6 * bringLen2 + 3 * bringLen3 := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hsqrt5_gt : 2 < Real.sqrt 5 := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1 : 1 < 1 + Real.sqrt 2 := by linarith
  have h12 : 1 + Real.sqrt 2 < (9 + 5 * Real.sqrt 5) / 4 := by linarith
  have h23 : (9 + 5 * Real.sqrt 5) / 4 < (11 + 5 * Real.sqrt 5) / 4 := by linarith
  have h34 : (11 + 5 * Real.sqrt 5) / 4 < (26 + 10 * Real.sqrt 5) / 4 := by linarith
  have hb_pos : 0 < bolzaSystole := by
    unfold bolzaSystole
    linarith [arccosh_pos h1]
  have hb_l1 : bolzaSystole < bringLen1 := by
    unfold bolzaSystole bringLen1
    linarith [arccosh_lt_arccosh (le_of_lt h1) h12]
  have hl1_l2 : bringLen1 < bringLen2 := by
    unfold bringLen1 bringLen2
    linarith [arccosh_lt_arccosh (by linarith) h23]
  have hl2_l3 : bringLen2 < bringLen3 := by
    unfold bringLen2 bringLen3
    linarith [arccosh_lt_arccosh (by linarith) h34]
  refine ⟨hb_pos, hb_l1, hl1_l2, hl2_l3, ?_, ?_, ?_, ?_, by linarith⟩
  · unfold bolzaSystole
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hypCosh_arccosh (le_of_lt h1)
  · unfold bringLen1
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hypCosh_arccosh (by linarith)
  · unfold bringLen2
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hypCosh_arccosh (by linarith)
  · unfold bringLen3
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hypCosh_arccosh (by linarith)

private lemma hypSinh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < hypSinh u := by
  unfold hypSinh
  have he : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have hneg : Real.exp (-u) < 1 := by
    rw [Real.exp_neg]
    exact inv_lt_one_of_one_lt₀ he
  linarith

private lemma hypCosh_gt_hypSinh {u : ℝ} : hypSinh u < hypCosh u := by
  unfold hypCosh hypSinh
  linarith [Real.exp_pos (-u)]

private lemma hypCosh_pos {u : ℝ} : 0 < hypCosh u := by
  unfold hypCosh
  linarith [Real.exp_pos u, Real.exp_pos (-u)]

private lemma pantsSeamCosh_gt_one {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 < pantsSeamCosh a b c := by
  unfold pantsSeamCosh
  have hsa : 0 < hypSinh (a / 2) := hypSinh_pos_of_pos (by linarith)
  have hsb : 0 < hypSinh (b / 2) := hypSinh_pos_of_pos (by linarith)
  have hca : hypSinh (a / 2) < hypCosh (a / 2) := hypCosh_gt_hypSinh
  have hcb : hypSinh (b / 2) < hypCosh (b / 2) := hypCosh_gt_hypSinh
  have hcc : 0 < hypCosh (c / 2) := hypCosh_pos
  have hden : 0 < hypSinh (a / 2) * hypSinh (b / 2) := mul_pos hsa hsb
  rw [one_lt_div hden]
  nlinarith

private lemma part3_hexagon_seam_law (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    1 < pantsSeamCosh a a b ∧
    1 < pantsSeamCosh a b a ∧
    pantsSeamCosh a b a = pantsSeamCosh b a a := by
  refine ⟨pantsSeamCosh_gt_one ha ha, pantsSeamCosh_gt_one ha hb, ?_⟩
  unfold pantsSeamCosh
  ring

/-! ### Part 4: Ramshaw's 8-Way Binary-Choice Dichotomy -/

private def prev3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

private lemma next3_prev3 (k : Fin 3) : next3 (prev3 k) = k := by
  rcases k with ⟨n, hn⟩
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

private lemma prev3_next3 (k : Fin 3) : prev3 (next3 k) = k := by
  rcases k with ⟨n, hn⟩
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

private lemma next3_ne_self (k : Fin 3) : next3 k ≠ k := by
  revert k; decide

private lemma prev3_ne_self (k : Fin 3) : prev3 k ≠ k := by
  revert k; decide

private lemma next3_ne_prev3 (k : Fin 3) : next3 k ≠ prev3 k := by
  revert k; decide

private lemma xor_cancel (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

private lemma pantsAdj_irrefl (σ : Fin 3 → Bool) (u : PantsV) : ¬ pantsAdj σ u u := by
  rintro (⟨_, hne⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
  · exact hne rfl
  · exact next3_ne_self u.1 h1.symm
  · exact next3_ne_self u.1 h1.symm

private lemma pantsAdj_symm (σ : Fin 3 → Bool) (u v : PantsV) :
    pantsAdj σ u v → pantsAdj σ v u := by
  rintro (⟨h1, h2⟩ | h | h)
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

private lemma pantsAdj_three_regular (σ : Fin 3 → Bool) (u : PantsV) :
    ∃ v₁ v₂ v₃ : PantsV,
      v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      rungAdj u v₁ ∧ cycleAdj σ u v₂ ∧ cycleAdj σ u v₃ ∧
      ∀ w : PantsV, pantsAdj σ u w → w = v₁ ∨ w = v₂ ∨ w = v₃ := by
  rcases u with ⟨uk, uc⟩
  let v₁ : PantsV := (uk, !uc)
  let v₂ : PantsV := (next3 uk, xor uc (σ uk))
  let v₃ : PantsV := (prev3 uk, xor uc (σ (prev3 uk)))
  refine ⟨v₁, v₂, v₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg Prod.fst h
    exact next3_ne_self uk h1.symm
  · intro h
    have h1 := congrArg Prod.fst h
    exact prev3_ne_self uk h1.symm
  · intro h
    have h1 := congrArg Prod.fst h
    exact next3_ne_prev3 uk h1
  · refine ⟨rfl, ?_⟩
    dsimp only [v₁]
    cases uc <;> decide
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨(next3_prev3 uk).symm, (xor_cancel uc (σ (prev3 uk))).symm⟩
  · rintro ⟨wk, wc⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left
      dsimp only [v₁]
      apply Prod.ext
      · exact h1.symm
      · cases uc <;> cases wc <;> simp_all
    · right; left
      dsimp only [v₂]
      exact Prod.ext h1 h2
    · right; right
      dsimp only [v₃]
      dsimp only at h1 h2
      have hwk : wk = prev3 uk := by
        rw [h1, prev3_next3]
      subst hwk
      exact Prod.ext rfl (by rw [h2, xor_cancel])

private lemma gauge_iso (σ₁ σ₂ : Fin 3 → Bool) (hp : twistParity σ₁ = twistParity σ₂) :
    ∃ f : PantsV → PantsV, IsPantsIso σ₁ σ₂ f := by
  let g : Fin 3 → Bool := fun k =>
    match k with
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => xor (σ₁ 0) (σ₂ 0)
    | ⟨2, _⟩ => xor (xor (σ₁ 0) (σ₂ 0)) (xor (σ₁ 1) (σ₂ 1))
  have hg : ∀ k : Fin 3, xor (g k) (g (next3 k)) = xor (σ₁ k) (σ₂ k) := by
    intro k
    have hpar : xor (xor (σ₁ 0) (σ₁ 1)) (σ₁ 2) = xor (xor (σ₂ 0) (σ₂ 1)) (σ₂ 2) := hp
    rcases k with ⟨n, hn⟩
    match n with
    | 0 =>
      change xor false (xor (σ₁ 0) (σ₂ 0)) = xor (σ₁ 0) (σ₂ 0)
      cases σ₁ 0 <;> cases σ₂ 0 <;> rfl
    | 1 =>
      change xor (xor (σ₁ 0) (σ₂ 0)) (xor (xor (σ₁ 0) (σ₂ 0)) (xor (σ₁ 1) (σ₂ 1))) =
        xor (σ₁ 1) (σ₂ 1)
      cases σ₁ 0 <;> cases σ₂ 0 <;> cases σ₁ 1 <;> cases σ₂ 1 <;> rfl
    | 2 =>
      change xor (xor (xor (σ₁ 0) (σ₂ 0)) (xor (σ₁ 1) (σ₂ 1))) false = xor (σ₁ 2) (σ₂ 2)
      cases h10 : σ₁ 0 <;> cases h11 : σ₁ 1 <;> cases h12 : σ₁ 2 <;>
        cases h20 : σ₂ 0 <;> cases h21 : σ₂ 1 <;> cases h22 : σ₂ 2 <;>
        simp [h10, h11, h12, h20, h21, h22] at hpar ⊢
  let f : PantsV → PantsV := fun p => (p.1, xor p.2 (g p.1))
  have hinv : ∀ p : PantsV, f (f p) = p := by
    rintro ⟨k, c⟩
    exact Prod.ext rfl (xor_cancel c (g k))
  refine ⟨f, Function.bijective_iff_has_inverse.mpr ⟨f, hinv, hinv⟩, ?_, ?_⟩
  · rintro ⟨k₁, c₁⟩ ⟨k₂, c₂⟩
    simp only [rungAdj, f]
    constructor
    · rintro ⟨rfl, hne⟩
      refine ⟨rfl, fun h => hne ?_⟩
      cases c₁ <;> cases c₂ <;> cases g k₁ <;> simp_all
    · rintro ⟨rfl, hne⟩
      refine ⟨rfl, fun h => hne ?_⟩
      rw [h]
  · rintro ⟨k₁, c₁⟩ ⟨k₂, c₂⟩
    have hstep : ∀ (a b : Fin 3) (x y : Bool),
        (b = next3 a ∧ y = xor x (σ₁ a)) ↔
        (b = next3 a ∧ xor y (g b) = xor (xor x (g a)) (σ₂ a)) := by
      intro a b x y
      constructor
      · rintro ⟨rfl, rfl⟩
        refine ⟨rfl, ?_⟩
        have hga := hg a
        cases x <;> cases h1 : g a <;> cases h2 : g (next3 a) <;>
          cases h3 : σ₁ a <;> cases h4 : σ₂ a <;> simp_all
      · rintro ⟨rfl, hy⟩
        refine ⟨rfl, ?_⟩
        have hga := hg a
        cases x <;> cases y <;> cases h1 : g a <;> cases h2 : g (next3 a) <;>
          cases h3 : σ₁ a <;> cases h4 : σ₂ a <;> simp_all
    simp only [cycleAdj, f]
    exact or_congr (hstep k₁ k₂ c₁ c₂) (hstep k₂ k₁ c₂ c₁)

private lemma not_hasTriangle_of_bipartite {σ : Fin 3 → Bool} (hb : IsBipartite σ) :
    ¬ HasTriangle σ := by
  rcases hb with ⟨col, hcol⟩
  rintro ⟨u, v, w, huv, hvw, hwu⟩
  have h1 := hcol u v huv
  have h2 := hcol v w hvw
  have h3 := hcol w u hwu
  cases hu : col u <;> cases hv : col v <;> cases hw : col w <;> simp_all

private lemma isBipartite_of_iso {σ₁ σ₂ : Fin 3 → Bool} {f : PantsV → PantsV}
    (hf : IsPantsIso σ₁ σ₂ f) (hb : IsBipartite σ₂) : IsBipartite σ₁ := by
  rcases hb with ⟨col, hcol⟩
  refine ⟨fun u => col (f u), fun u v huv => hcol (f u) (f v) ?_⟩
  rcases huv with hr | hc
  · exact Or.inl ((hf.2.1 u v).mp hr)
  · exact Or.inr ((hf.2.2 u v).mp hc)

private lemma hasTriangle_of_iso {σ₁ σ₂ : Fin 3 → Bool} {f : PantsV → PantsV}
    (hf : IsPantsIso σ₁ σ₂ f) (ht : HasTriangle σ₁) : HasTriangle σ₂ := by
  rcases ht with ⟨u, v, w, huv, hvw, hwu⟩
  have hmap : ∀ a b, pantsAdj σ₁ a b → pantsAdj σ₂ (f a) (f b) := by
    intro a b hab
    rcases hab with hr | hc
    · exact Or.inl ((hf.2.1 a b).mp hr)
    · exact Or.inr ((hf.2.2 a b).mp hc)
  exact ⟨f u, f v, f w, hmap u v huv, hmap v w hvw, hmap w u hwu⟩

private lemma iso_symm {σ₁ σ₂ : Fin 3 → Bool} {f : PantsV → PantsV}
    (hf : IsPantsIso σ₁ σ₂ f) : ∃ g : PantsV → PantsV, IsPantsIso σ₂ σ₁ g := by
  have hbij := Function.bijective_iff_has_inverse.mp hf.1
  rcases hbij with ⟨g, hgf, hfg⟩
  refine ⟨g, Function.bijective_iff_has_inverse.mpr ⟨f, hfg, hgf⟩, ?_, ?_⟩
  · intro u v
    have h := hf.2.1 (g u) (g v)
    rw [hfg u, hfg v] at h
    exact h.symm
  · intro u v
    have h := hf.2.2 (g u) (g v)
    rw [hfg u, hfg v] at h
    exact h.symm

private lemma sigmaK33_bipartite : IsBipartite sigmaK33 := by
  let col : PantsV → Bool := fun p => if p.1 = 2 then !p.2 else p.2
  refine ⟨col, ?_⟩
  rintro ⟨⟨k₁, hk₁⟩, c₁⟩ ⟨⟨k₂, hk₂⟩, c₂⟩ h
  match k₁, k₂, c₁, c₂ with
  | 0, 0, false, false | 0, 0, false, true | 0, 0, true, false | 0, 0, true, true
  | 0, 1, false, false | 0, 1, false, true | 0, 1, true, false | 0, 1, true, true
  | 0, 2, false, false | 0, 2, false, true | 0, 2, true, false | 0, 2, true, true
  | 1, 0, false, false | 1, 0, false, true | 1, 0, true, false | 1, 0, true, true
  | 1, 1, false, false | 1, 1, false, true | 1, 1, true, false | 1, 1, true, true
  | 1, 2, false, false | 1, 2, false, true | 1, 2, true, false | 1, 2, true, true
  | 2, 0, false, false | 2, 0, false, true | 2, 0, true, false | 2, 0, true, true
  | 2, 1, false, false | 2, 1, false, true | 2, 1, true, false | 2, 1, true, true
  | 2, 2, false, false | 2, 2, false, true | 2, 2, true, false | 2, 2, true, true =>
    simp [col, pantsAdj, rungAdj, cycleAdj, sigmaK33, next3] at h ⊢

private lemma sigmaPrism_hasTriangle : HasTriangle sigmaPrism := by
  refine ⟨(0, false), (1, false), (2, false), ?_, ?_, ?_⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

private lemma part4_ramshaw_dichotomy (σ : Fin 3 → Bool) :
    (∀ u : PantsV, ¬ pantsAdj σ u u) ∧
    (∀ u v : PantsV, pantsAdj σ u v → pantsAdj σ v u) ∧
    (∀ u : PantsV, ∃ v₁ v₂ v₃ : PantsV,
      v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      rungAdj u v₁ ∧ cycleAdj σ u v₂ ∧ cycleAdj σ u v₃ ∧
      ∀ w : PantsV, pantsAdj σ u w → w = v₁ ∨ w = v₂ ∨ w = v₃) ∧
    (twistParity σ = true →
      IsBipartite σ ∧ ¬ HasTriangle σ ∧ ∃ f, IsPantsIso σ sigmaK33 f) ∧
    (twistParity σ = false →
      ¬ IsBipartite σ ∧ HasTriangle σ ∧ ∃ f, IsPantsIso σ sigmaPrism f) := by
  refine ⟨pantsAdj_irrefl σ, pantsAdj_symm σ, pantsAdj_three_regular σ, ?_, ?_⟩
  · intro hp
    have hpar : twistParity σ = twistParity sigmaK33 := by
      rw [hp]; rfl
    rcases gauge_iso σ sigmaK33 hpar with ⟨f, hf⟩
    have hb : IsBipartite σ := isBipartite_of_iso hf sigmaK33_bipartite
    exact ⟨hb, not_hasTriangle_of_bipartite hb, f, hf⟩
  · intro hp
    have hpar : twistParity σ = twistParity sigmaPrism := by
      rw [hp]; rfl
    rcases gauge_iso σ sigmaPrism hpar with ⟨f, hf⟩
    rcases iso_symm hf with ⟨g, hg⟩
    have ht : HasTriangle σ := hasTriangle_of_iso hg sigmaPrism_hasTriangle
    exact ⟨fun hb => not_hasTriangle_of_bipartite hb ht, ht, f, hf⟩

/-! ### Part 5: Explicit Faithful $D_6$ Symmetry on $K_{3,3}$ and $K_3 \square K_2$ -/

private def toFin6K33 : PantsV → Fin 6
  | (⟨0, _⟩, false) => 0
  | (⟨1, _⟩, true)  => 1
  | (⟨2, _⟩, true)  => 2
  | (⟨0, _⟩, true)  => 3
  | (⟨1, _⟩, false) => 4
  | (⟨2, _⟩, false) => 5

private def ofFin6K33 : Fin 6 → PantsV
  | ⟨0, _⟩ => (0, false)
  | ⟨1, _⟩ => (1, true)
  | ⟨2, _⟩ => (2, true)
  | ⟨3, _⟩ => (0, true)
  | ⟨4, _⟩ => (1, false)
  | ⟨5, _⟩ => (2, false)

private def actD6Fin6 (g : D6) (i : Fin 6) : Fin 6 :=
  if g.2 then g.1 - i else g.1 + i

private def actK33 (g : D6) (v : PantsV) : PantsV :=
  ofFin6K33 (actD6Fin6 g (toFin6K33 v))

private def invD6 (g : D6) : D6 :=
  if g.2 then g else (-g.1, false)

private lemma toFin6K33_ofFin6K33 (i : Fin 6) : toFin6K33 (ofFin6K33 i) = i := by
  decide +revert

private lemma ofFin6K33_toFin6K33 (v : PantsV) : ofFin6K33 (toFin6K33 v) = v := by
  decide +revert

private lemma actK33_inv (g : D6) (v : PantsV) : actK33 (invD6 g) (actK33 g v) = v := by
  decide +revert

private lemma actK33_inv' (g : D6) (v : PantsV) : actK33 g (actK33 (invD6 g) v) = v := by
  decide +revert

private def actPrism (g : D6) (v : PantsV) : PantsV :=
  let k1 : Fin 3 := if g.2 then -v.1 else v.1
  let k2 : Fin 3 := ⟨(k1.val + g.1.val) % 3, Nat.mod_lt _ (by decide)⟩
  let c2 : Bool := if g.1.val % 2 = 1 then !v.2 else v.2
  (k2, c2)

private lemma actPrism_bij (g : D6) : Function.Bijective (actPrism g) := by
  let ginv : D6 :=
    if g.2 then g
    else (⟨(6 - g.1.val) % 6, Nat.mod_lt _ (by decide)⟩, false)
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨actPrism ginv, ?_, ?_⟩
  · have h : ∀ (g : D6) (v : PantsV),
        actPrism (if g.2 then g else (⟨(6 - g.1.val) % 6, Nat.mod_lt _ (by decide)⟩, false))
          (actPrism g v) = v := by decide
    exact h g
  · have h : ∀ (g : D6) (v : PantsV),
        actPrism g
          (actPrism (if g.2 then g else (⟨(6 - g.1.val) % 6, Nat.mod_lt _ (by decide)⟩, false)) v) =
        v := by decide
    exact h g

private instance : DecidableRel rungAdj := fun u v => by
  unfold rungAdj; infer_instance

private instance (σ : Fin 3 → Bool) : DecidableRel (cycleAdj σ) := fun u v => by
  unfold cycleAdj; infer_instance

private lemma part5_d6_symmetry :
    (∃ act : D6 → PantsV → PantsV,
      (∀ g : D6, IsPantsIso sigmaK33 sigmaK33 (act g)) ∧
      (∀ g₁ g₂ : D6, (∀ v : PantsV, act g₁ v = act g₂ v) → g₁ = g₂) ∧
      (∀ u v : PantsV, ∃ g : D6, act g u = v) ∧
      (∀ u₁ v₁ u₂ v₂ : PantsV, rungAdj u₁ v₁ → rungAdj u₂ v₂ →
        ∃ g : D6, (act g u₁ = u₂ ∧ act g v₁ = v₂) ∨ (act g u₁ = v₂ ∧ act g v₁ = u₂)) ∧
      (∀ u₁ v₁ u₂ v₂ : PantsV, cycleAdj sigmaK33 u₁ v₁ → cycleAdj sigmaK33 u₂ v₂ →
        ∃ g : D6, (act g u₁ = u₂ ∧ act g v₁ = v₂) ∨ (act g u₁ = v₂ ∧ act g v₁ = u₂))) ∧
    (∃ act : D6 → PantsV → PantsV,
      (∀ g : D6, IsPantsIso sigmaPrism sigmaPrism (act g)) ∧
      (∀ g₁ g₂ : D6, (∀ v : PantsV, act g₁ v = act g₂ v) → g₁ = g₂) ∧
      (∀ u v : PantsV, ∃ g : D6, act g u = v) ∧
      (∀ u₁ v₁ u₂ v₂ : PantsV, rungAdj u₁ v₁ → rungAdj u₂ v₂ →
        ∃ g : D6, (act g u₁ = u₂ ∧ act g v₁ = v₂) ∨ (act g u₁ = v₂ ∧ act g v₁ = u₂)) ∧
      (∀ u₁ v₁ u₂ v₂ : PantsV, cycleAdj sigmaPrism u₁ v₁ → cycleAdj sigmaPrism u₂ v₂ →
        ∃ g : D6, (act g u₁ = u₂ ∧ act g v₁ = v₂) ∨ (act g u₁ = v₂ ∧ act g v₁ = u₂))) := by
  constructor
  · refine ⟨actK33, ?_, ?_, ?_, ?_, ?_⟩
    · intro g
      refine ⟨Function.bijective_iff_has_inverse.mpr ⟨actK33 (invD6 g), actK33_inv g, actK33_inv' g⟩,
        ?_, ?_⟩
      · revert g; decide
      · revert g; decide
    · decide
    · decide
    · decide
    · decide
  · refine ⟨actPrism, ?_, ?_, ?_, ?_, ?_⟩
    · intro g
      refine ⟨actPrism_bij g, ?_, ?_⟩
      · revert g; decide
      · revert g; decide
    · decide
    · decide
    · decide
    · decide

theorem main_proof : type_of% @OMA.S_mo_360089.main :=
  ⟨part1_euler_and_divisibility,
   part2_hyperbolic_lengths,
   part3_hexagon_seam_law,
   part4_ramshaw_dichotomy,
   part5_d6_symmetry⟩

end OMA.P_mo_360089

theorem OMA.solution : type_of% @OMA.S_mo_360089.main :=
  OMA.P_mo_360089.main_proof
