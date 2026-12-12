import OMAStatements.S_mo_319191

namespace OMA.P_mo_319191

open OMA.S_mo_319191

noncomputable section

private lemma SL2Z_ext {g h : SL2Z}
    (ha : g.a = h.a) (hb : g.b = h.b) (hc : g.c = h.c) (hd : g.d = h.d) : g = h := by
  cases g; cases h; simp_all

local instance : DecidableEq SL2Z := fun g h =>
  if h1 : g.a = h.a ∧ g.b = h.b ∧ g.c = h.c ∧ g.d = h.d then
    isTrue (SL2Z_ext h1.1 h1.2.1 h1.2.2.1 h1.2.2.2)
  else
    isFalse (fun heq => h1 (by subst heq; exact ⟨rfl, rfl, rfl, rfl⟩))

private lemma SL2Z_mul_assoc (g h k : SL2Z) :
    SL2Z.mul (SL2Z.mul g h) k = SL2Z.mul g (SL2Z.mul h k) := by
  apply SL2Z_ext <;> dsimp only [SL2Z.mul] <;> ring

private lemma SL2Z_one_mul (g : SL2Z) : SL2Z.mul SL2Z.one g = g := by
  apply SL2Z_ext <;> dsimp only [SL2Z.mul, SL2Z.one] <;> ring

private lemma SL2Z_mul_one (g : SL2Z) : SL2Z.mul g SL2Z.one = g := by
  apply SL2Z_ext <;> dsimp only [SL2Z.mul, SL2Z.one] <;> ring

private lemma SL2Z_mul_inv (g : SL2Z) : SL2Z.mul g (SL2Z.inv g) = SL2Z.one := by
  have h := g.det_eq
  apply SL2Z_ext <;> dsimp only [SL2Z.mul, SL2Z.inv, SL2Z.one] <;> linarith

private lemma SL2Z_inv_mul (g : SL2Z) : SL2Z.mul (SL2Z.inv g) g = SL2Z.one := by
  have h := g.det_eq
  apply SL2Z_ext <;> dsimp only [SL2Z.mul, SL2Z.inv, SL2Z.one] <;> linarith

private lemma SL2Z_inv_mul_rev (g h : SL2Z) :
    SL2Z.inv (SL2Z.mul g h) = SL2Z.mul (SL2Z.inv h) (SL2Z.inv g) := by
  apply SL2Z_ext <;> dsimp only [SL2Z.mul, SL2Z.inv] <;> ring

private lemma inGamma0_one (M : ℕ) : InGamma0 M SL2Z.one := by
  dsimp only [InGamma0, SL2Z.one]
  exact dvd_zero _

private lemma inGamma0_mul {M : ℕ} {g h : SL2Z} (hg : InGamma0 M g) (hh : InGamma0 M h) :
    InGamma0 M (SL2Z.mul g h) := by
  dsimp only [InGamma0, SL2Z.mul] at *
  exact dvd_add (dvd_mul_of_dvd_left hg _) (dvd_mul_of_dvd_right hh _)

private lemma inGamma0_inv {M : ℕ} {g : SL2Z} (hg : InGamma0 M g) :
    InGamma0 M (SL2Z.inv g) := by
  dsimp only [InGamma0, SL2Z.inv] at *
  exact dvd_neg.mpr hg

private lemma inGamma0_of_dvd {N M : ℕ} (hNM : N ∣ M) {g : SL2Z} (hg : InGamma0 M g) :
    InGamma0 N g :=
  dvd_trans (Int.ofNat_dvd.mpr hNM) hg

private lemma jFactor_ne_zero (g : SL2Z) {z : ℂ} (hz : 0 < z.im) : jFactor g z ≠ 0 := by
  intro h0
  have him : (jFactor g z).im = 0 := by rw [h0]; simp
  dsimp only [jFactor] at him
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero] at him
  have hc0 : (g.c : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right (ne_of_gt hz)
  have hcz : g.c = 0 := by exact_mod_cast hc0
  have hre : (jFactor g z).re = 0 := by rw [h0]; simp
  dsimp only [jFactor] at hre
  rw [hcz] at hre
  simp only [Int.cast_zero, zero_mul, zero_add, Complex.intCast_re] at hre
  have hdz : g.d = 0 := by exact_mod_cast hre
  have hdet := g.det_eq
  rw [hcz, hdz] at hdet
  omega

private lemma mobius_im_pos (g : SL2Z) {z : ℂ} (hz : 0 < z.im) : 0 < (mobius g z).im := by
  dsimp only [mobius]
  have hne : jFactor g z ≠ 0 := jFactor_ne_zero g hz
  have hns : 0 < Complex.normSq (jFactor g z) := Complex.normSq_pos.mpr hne
  rw [Complex.div_im]
  have hnum : ((g.a : ℂ) * z + (g.b : ℂ)).im * (jFactor g z).re -
      ((g.a : ℂ) * z + (g.b : ℂ)).re * (jFactor g z).im = z.im := by
    dsimp only [jFactor]
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
      Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, sub_zero]
    have hdet : (g.a : ℝ) * (g.d : ℝ) - (g.b : ℝ) * (g.c : ℝ) = 1 := by
      exact_mod_cast g.det_eq
    nlinarith
  have hdiv : ((g.a : ℂ) * z + (g.b : ℂ)).im * (jFactor g z).re / Complex.normSq (jFactor g z) -
      ((g.a : ℂ) * z + (g.b : ℂ)).re * (jFactor g z).im / Complex.normSq (jFactor g z) =
      z.im / Complex.normSq (jFactor g z) := by
    rw [← sub_div, hnum]
  rw [hdiv]
  exact div_pos hz hns

private lemma jFactor_mul (g h : SL2Z) {z : ℂ} (hz : 0 < z.im) :
    jFactor (SL2Z.mul g h) z = jFactor g (mobius h z) * jFactor h z := by
  have hne : jFactor h z ≠ 0 := jFactor_ne_zero h hz
  dsimp only [jFactor, mobius, SL2Z.mul] at hne ⊢
  push_cast
  field_simp [hne]
  ring

private lemma mobius_mul (g h : SL2Z) {z : ℂ} (hz : 0 < z.im) :
    mobius (SL2Z.mul g h) z = mobius g (mobius h z) := by
  have hne1 : jFactor h z ≠ 0 := jFactor_ne_zero h hz
  have hne2 : jFactor g (mobius h z) ≠ 0 := jFactor_ne_zero g (mobius_im_pos h hz)
  rw [mobius, mobius, jFactor_mul g h hz]
  dsimp only [SL2Z.mul, jFactor, mobius] at hne1 hne2 ⊢
  push_cast
  field_simp [hne1, hne2]
  ring

private lemma slash_mul (k : ℤ) (f : ℂ → ℂ) (g h : SL2Z) {z : ℂ} (hz : 0 < z.im) :
    slash k f (SL2Z.mul g h) z = slash k (slash k f g) h z := by
  dsimp only [slash]
  rw [jFactor_mul g h hz, mobius_mul g h hz, mul_zpow]
  ring

private lemma slash_one (k : ℤ) (f : ℂ → ℂ) (z : ℂ) :
    slash k f SL2Z.one z = f z := by
  simp [slash, jFactor, mobius, SL2Z.one]

private lemma slash_mul_fn (k₁ k₂ : ℤ) (f g : ℂ → ℂ) (r : SL2Z) {z : ℂ} (hz : 0 < z.im) :
    slash (k₁ + k₂) (fun w => f w * g w) r z = slash k₁ f r z * slash k₂ g r z := by
  dsimp only [slash]
  rw [neg_add, zpow_add₀ (jFactor_ne_zero r hz)]
  ring

private lemma slash_list_sum (k : ℤ) (fs : List (ℂ → ℂ)) (r : SL2Z) (z : ℂ) :
    slash k (fun w => (fs.map (fun f => f w)).sum) r z =
      (fs.map (fun f => slash k f r z)).sum := by
  induction fs with
  | nil => simp [slash]
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons]
    dsimp only [slash] at ih ⊢
    rw [mul_add, ih]

private lemma list_map_sum_eq_finset_sum (R : List SL2Z) (hnd : R.Nodup) (F : SL2Z → ℂ) :
    (R.map F).sum = ∑ r ∈ R.toFinset, F r := by
  induction R with
  | nil => simp
  | cons r rs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simp [hnd.1]), ih hnd.2]

private lemma traceOp_transversal_shift {N M : ℕ}
    {R₁ R₂ : List SL2Z} (hR₁ : IsRightTransversal M N R₁) (hR₂ : IsRightTransversal M N R₂)
    {δ : SL2Z} (hδ : InGamma0 N δ) :
    R₁.length = R₂.length ∧
    ∀ (k : ℤ) (f : ℂ → ℂ), IsWeightKInvariant k M f →
      ∀ z : ℂ, 0 < z.im →
        ∑ r ∈ R₁.toFinset, slash k f (SL2Z.mul r δ) z =
        ∑ r' ∈ R₂.toFinset, slash k f r' z := by
  have hmap1 : ∀ r ∈ R₁, ∃! r', r' ∈ R₂ ∧ InGamma0 M (SL2Z.mul (SL2Z.mul r δ) (SL2Z.inv r')) :=
    fun r hr => hR₂.2.2 (SL2Z.mul r δ) (inGamma0_mul (hR₁.1 r hr) hδ)
  have hmap2 : ∀ r' ∈ R₂,
      ∃! r, r ∈ R₁ ∧ InGamma0 M (SL2Z.mul (SL2Z.mul r' (SL2Z.inv δ)) (SL2Z.inv r)) :=
    fun r' hr' => hR₁.2.2 (SL2Z.mul r' (SL2Z.inv δ))
      (inGamma0_mul (hR₂.1 r' hr') (inGamma0_inv hδ))
  let φ : SL2Z → SL2Z := fun r =>
    if hr : r ∈ R₁ then Classical.choose (hmap1 r hr) else SL2Z.one
  let ψ : SL2Z → SL2Z := fun r' =>
    if hr' : r' ∈ R₂ then Classical.choose (hmap2 r' hr') else SL2Z.one
  have hφ_spec : ∀ r (hr : r ∈ R₁),
      φ r ∈ R₂ ∧ InGamma0 M (SL2Z.mul (SL2Z.mul r δ) (SL2Z.inv (φ r))) := fun r hr => by
    dsimp only [φ]; rw [dif_pos hr]
    exact (Classical.choose_spec (hmap1 r hr)).1
  have hψ_spec : ∀ r' (hr' : r' ∈ R₂),
      ψ r' ∈ R₁ ∧ InGamma0 M (SL2Z.mul (SL2Z.mul r' (SL2Z.inv δ)) (SL2Z.inv (ψ r'))) :=
    fun r' hr' => by
      dsimp only [ψ]; rw [dif_pos hr']
      exact (Classical.choose_spec (hmap2 r' hr')).1
  have hψφ : ∀ r (hr : r ∈ R₁), ψ (φ r) = r := by
    intro r hr
    have h1 := hφ_spec r hr
    have hinv : InGamma0 M (SL2Z.mul (SL2Z.mul (φ r) (SL2Z.inv δ)) (SL2Z.inv r)) := by
      have hcomm : SL2Z.mul (SL2Z.mul (φ r) (SL2Z.inv δ)) (SL2Z.inv r) =
          SL2Z.inv (SL2Z.mul (SL2Z.mul r δ) (SL2Z.inv (φ r))) := by
        rw [SL2Z_inv_mul_rev, SL2Z_inv_mul_rev]
        have hinv2 : SL2Z.inv (SL2Z.inv (φ r)) = φ r := by
          apply SL2Z_ext <;> simp [SL2Z.inv]
        rw [hinv2, SL2Z_mul_assoc]
      rw [hcomm]
      exact inGamma0_inv h1.2
    have huniq := (Classical.choose_spec (hmap2 (φ r) h1.1)).2
    have heq1 : ψ (φ r) = Classical.choose (hmap2 (φ r) h1.1) := by
      dsimp only [ψ]; rw [dif_pos h1.1]
    rw [heq1]
    exact (huniq r ⟨hr, hinv⟩).symm
  have hφψ : ∀ r' (hr' : r' ∈ R₂), φ (ψ r') = r' := by
    intro r' hr'
    have h1 := hψ_spec r' hr'
    have hinv : InGamma0 M (SL2Z.mul (SL2Z.mul (ψ r') δ) (SL2Z.inv r')) := by
      have hcomm : SL2Z.mul (SL2Z.mul (ψ r') δ) (SL2Z.inv r') =
          SL2Z.inv (SL2Z.mul (SL2Z.mul r' (SL2Z.inv δ)) (SL2Z.inv (ψ r'))) := by
        rw [SL2Z_inv_mul_rev, SL2Z_inv_mul_rev]
        have hinv1 : SL2Z.inv (SL2Z.inv (ψ r')) = ψ r' := by
          apply SL2Z_ext <;> simp [SL2Z.inv]
        have hinv2 : SL2Z.inv (SL2Z.inv δ) = δ := by
          apply SL2Z_ext <;> simp [SL2Z.inv]
        rw [hinv1, hinv2, SL2Z_mul_assoc]
      rw [hcomm]
      exact inGamma0_inv h1.2
    have huniq := (Classical.choose_spec (hmap1 (ψ r') h1.1)).2
    have heq1 : φ (ψ r') = Classical.choose (hmap1 (ψ r') h1.1) := by
      dsimp only [φ]; rw [dif_pos h1.1]
    rw [heq1]
    exact (huniq r' ⟨hr', hinv⟩).symm
  have hcard : R₁.toFinset.card = R₂.toFinset.card := by
    refine Finset.card_nbij' φ ψ ?_ ?_ ?_ ?_
    · intro r hr; exact List.mem_toFinset.mpr (hφ_spec r (List.mem_toFinset.mp hr)).1
    · intro r' hr'; exact List.mem_toFinset.mpr (hψ_spec r' (List.mem_toFinset.mp hr')).1
    · intro r hr; exact hψφ r (List.mem_toFinset.mp hr)
    · intro r' hr'; exact hφψ r' (List.mem_toFinset.mp hr')
  have hlen : R₁.length = R₂.length := by
    rw [← List.toFinset_card_of_nodup hR₁.2.1, ← List.toFinset_card_of_nodup hR₂.2.1]
    exact hcard
  refine ⟨hlen, ?_⟩
  intro k f hf z hz
  refine Finset.sum_nbij' φ ψ ?_ ?_ ?_ ?_ ?_
  · intro r hr; exact List.mem_toFinset.mpr (hφ_spec r (List.mem_toFinset.mp hr)).1
  · intro r' hr'; exact List.mem_toFinset.mpr (hψ_spec r' (List.mem_toFinset.mp hr')).1
  · intro r hr; exact hψφ r (List.mem_toFinset.mp hr)
  · intro r' hr'; exact hφψ r' (List.mem_toFinset.mp hr')
  · intro r hr
    have hspec := hφ_spec r (List.mem_toFinset.mp hr)
    let γ := SL2Z.mul (SL2Z.mul r δ) (SL2Z.inv (φ r))
    have hγ : InGamma0 M γ := hspec.2
    have hdecomp : SL2Z.mul r δ = SL2Z.mul γ (φ r) := by
      dsimp only [γ]
      rw [SL2Z_mul_assoc, SL2Z_inv_mul, SL2Z_mul_one]
    rw [hdecomp, slash_mul k f γ (φ r) hz]
    have hpos : 0 < (mobius (φ r) z).im := mobius_im_pos (φ r) hz
    have hinv := hf γ hγ (mobius (φ r) z) hpos
    dsimp only [slash] at hinv ⊢
    rw [hinv]

private lemma list_sum_swap {α β : Type*} (xs : List α) (ys : List β) (F : α → β → ℂ) :
    (ys.map (fun y => (xs.map (fun x => F x y)).sum)).sum =
    (xs.map (fun x => (ys.map (fun y => F x y)).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.map_cons, List.sum_cons]
      rw [ihy]
      ring

private lemma list_sum_flatMap {α : Type*} (xs : List α) (F : α → List ℂ) :
    (xs.flatMap F).sum = (xs.map (fun x => (F x).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

private lemma list_nodup_flatMap_prod {R₁ R₂ : List SL2Z}
    (h1 : R₁.Nodup) (h2 : R₂.Nodup)
    (hinj : ∀ r₁ ∈ R₁, ∀ r₁' ∈ R₁, ∀ r₂ ∈ R₂, ∀ r₂' ∈ R₂,
      SL2Z.mul r₁ r₂ = SL2Z.mul r₁' r₂' → r₁ = r₁' ∧ r₂ = r₂') :
    (R₁.flatMap (fun r₁ => R₂.map (fun r₂ => SL2Z.mul r₁ r₂))).Nodup := by
  induction R₁ with
  | nil => simp
  | cons r₁ rs ih =>
    rw [List.nodup_cons] at h1
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · refine h2.map_on ?_
      intro a ha b hb hab
      exact (hinj r₁ (List.mem_cons_self ..) r₁ (List.mem_cons_self ..) a ha b hb hab).2
    · apply ih h1.2
      intro a ha b hb c hc d hd heq
      exact hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) c hc d hd heq
    · intro x hx y hy hxy
      subst hxy
      rw [List.mem_map] at hx
      rw [List.mem_flatMap] at hy
      rcases hx with ⟨r₂, hr₂, rfl⟩
      rcases hy with ⟨r₁', hr₁', hmem⟩
      rw [List.mem_map] at hmem
      rcases hmem with ⟨r₂', hr₂', heq⟩
      have heq' := hinj r₁ (List.mem_cons_self ..) r₁' (List.mem_cons_of_mem _ hr₁')
        r₂ hr₂ r₂' hr₂' heq.symm
      exact h1.1 (heq'.1 ▸ hr₁')

private lemma list_sum_mul_right {α : Type*} (xs : List α) (F : α → ℂ) (c : ℂ) :
    (xs.map (fun x => F x * c)).sum = (xs.map F).sum * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma part1 (N M : ℕ) (_hNM : N ∣ M) (R : List SL2Z) (hR : IsRightTransversal M N R) :
    (∀ (k : ℤ) (f : ℂ → ℂ), IsWeightKInvariant k M f →
      IsWeightKInvariant k N (traceOp k R f)) ∧
    (∀ (k : ℤ) (g : ℂ → ℂ), IsWeightKInvariant k N g →
      ∀ z : ℂ, 0 < z.im → traceOp k R g z = (R.length : ℂ) * g z) ∧
    (∀ (k₁ k₂ : ℤ) (f g : ℂ → ℂ), IsWeightKInvariant k₁ M f → IsWeightKInvariant k₂ N g →
      ∀ z : ℂ, 0 < z.im →
        traceOp (k₁ + k₂) R (fun w => f w * g w) z = traceOp k₁ R f z * g z) ∧
    (∀ (K : ℕ), N ∣ K → K ∣ M → ∀ (R₁ R₂ : List SL2Z),
      IsRightTransversal M K R₁ → IsRightTransversal K N R₂ →
      let R₁₂ := R₁.flatMap (fun r₁ => R₂.map (fun r₂ => SL2Z.mul r₁ r₂))
      IsRightTransversal M N R₁₂ ∧
      ∀ (k : ℤ) (f : ℂ → ℂ) (z : ℂ), 0 < z.im →
        traceOp k R₂ (traceOp k R₁ f) z = traceOp k R₁₂ f z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1a: Γ_0(N)-invariance
    intro k f hf δ hδ z hz
    have hfun : traceOp k R f = fun w => ((R.map (fun r => slash k f r)).map (fun F => F w)).sum := by
      ext w; simp [traceOp, List.map_map, Function.comp_def]
    rw [hfun, slash_list_sum]
    simp only [List.map_map, Function.comp_def]
    have hstep : (R.map (fun r => slash k (slash k f r) δ z)).sum =
        (R.map (fun r => slash k f (SL2Z.mul r δ) z)).sum := by
      congr 1
      apply List.map_congr_left
      intro r _
      exact (slash_mul k f r δ hz).symm
    rw [hstep, list_map_sum_eq_finset_sum R hR.2.1 (fun r => slash k f (SL2Z.mul r δ) z),
      list_map_sum_eq_finset_sum R hR.2.1 (fun r => slash k f r z)]
    exact (traceOp_transversal_shift hR hR hδ).2 k f hf z hz
  · -- Part 1b: Scaling on Γ_0(N)-forms
    intro k g hg z hz
    unfold traceOp
    have hmap : R.map (fun r => slash k g r z) = R.map (fun _ => g z) := by
      apply List.map_congr_left
      intro r hr
      exact hg r (hR.1 r hr) z hz
    rw [hmap, List.map_const', List.sum_replicate, nsmul_eq_mul]
  · -- Part 1c: Projection formula
    intro k₁ k₂ f g _hf hg z hz
    unfold traceOp
    have hmap : R.map (fun r => slash (k₁ + k₂) (fun w => f w * g w) r z) =
        R.map (fun r => slash k₁ f r z * g z) := by
      apply List.map_congr_left
      intro r hr
      rw [slash_mul_fn k₁ k₂ f g r hz, hg r (hR.1 r hr) z hz]
    rw [hmap, list_sum_mul_right]
  · -- Part 1d: Tower transitivity
    intro K hNK hKM R₁ R₂ hR₁ hR₂ R₁₂
    have hinj : ∀ r₁ ∈ R₁, ∀ r₁' ∈ R₁, ∀ r₂ ∈ R₂, ∀ r₂' ∈ R₂,
        SL2Z.mul r₁ r₂ = SL2Z.mul r₁' r₂' → r₁ = r₁' ∧ r₂ = r₂' := by
      intro r₁ hr₁ r₁' hr₁' r₂ hr₂ r₂' hr₂' heq
      have h2eq : InGamma0 K (SL2Z.mul r₂ (SL2Z.inv r₂')) := by
        have hrel : SL2Z.mul r₂ (SL2Z.inv r₂') = SL2Z.mul (SL2Z.inv r₁) r₁' := by
          calc SL2Z.mul r₂ (SL2Z.inv r₂')
              = SL2Z.mul (SL2Z.mul (SL2Z.inv r₁) (SL2Z.mul r₁ r₂)) (SL2Z.inv r₂') := by
                rw [← SL2Z_mul_assoc, SL2Z_inv_mul, SL2Z_one_mul]
            _ = SL2Z.mul (SL2Z.mul (SL2Z.inv r₁) (SL2Z.mul r₁' r₂')) (SL2Z.inv r₂') := by rw [heq]
            _ = SL2Z.mul (SL2Z.inv r₁) r₁' := by
                rw [SL2Z_mul_assoc, SL2Z_mul_assoc, SL2Z_mul_inv, SL2Z_mul_one]
        rw [hrel]
        exact inGamma0_mul (inGamma0_inv (hR₁.1 r₁ hr₁)) (hR₁.1 r₁' hr₁')
      have hr2_eq : r₂ = r₂' := by
        have huniq := hR₂.2.2 r₂ (hR₂.1 r₂ hr₂)
        have hself : InGamma0 K (SL2Z.mul r₂ (SL2Z.inv r₂)) := by
          rw [SL2Z_mul_inv]; exact inGamma0_one K
        exact (huniq.unique ⟨hr₂, hself⟩ ⟨hr₂', h2eq⟩)
      subst hr2_eq
      have hr1_eq : r₁ = r₁' := by
        calc r₁ = SL2Z.mul (SL2Z.mul r₁ r₂) (SL2Z.inv r₂) := by
              rw [SL2Z_mul_assoc, SL2Z_mul_inv, SL2Z_mul_one]
          _ = SL2Z.mul (SL2Z.mul r₁' r₂) (SL2Z.inv r₂) := by rw [heq]
          _ = r₁' := by rw [SL2Z_mul_assoc, SL2Z_mul_inv, SL2Z_mul_one]
      exact ⟨hr1_eq, rfl⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro r hr
      rw [List.mem_flatMap] at hr
      rcases hr with ⟨r₁, hr₁, hr₂⟩
      rw [List.mem_map] at hr₂
      rcases hr₂ with ⟨r₂, hr₂, rfl⟩
      exact inGamma0_mul (inGamma0_of_dvd hNK (hR₁.1 r₁ hr₁)) (hR₂.1 r₂ hr₂)
    · exact list_nodup_flatMap_prod hR₁.2.1 hR₂.2.1 hinj
    · intro δ hδ
      obtain ⟨r₂, ⟨hr₂, hδ₂⟩, huniq₂⟩ := hR₂.2.2 δ hδ
      obtain ⟨r₁, ⟨hr₁, hδ₁⟩, huniq₁⟩ := hR₁.2.2 (SL2Z.mul δ (SL2Z.inv r₂)) hδ₂
      refine ⟨SL2Z.mul r₁ r₂, ⟨?_, ?_⟩, ?_⟩
      · rw [List.mem_flatMap]
        exact ⟨r₁, hr₁, List.mem_map.mpr ⟨r₂, hr₂, rfl⟩⟩
      · rw [SL2Z_inv_mul_rev, ← SL2Z_mul_assoc]
        exact hδ₁
      · intro r ⟨hr_mem, hδr⟩
        rw [List.mem_flatMap] at hr_mem
        rcases hr_mem with ⟨r₁', hr₁', hr₂'⟩
        rw [List.mem_map] at hr₂'
        rcases hr₂' with ⟨r₂', hr₂', rfl⟩
        have hδ₂' : InGamma0 K (SL2Z.mul δ (SL2Z.inv r₂')) := by
          have hrel : SL2Z.mul δ (SL2Z.inv r₂') =
              SL2Z.mul (SL2Z.mul δ (SL2Z.inv (SL2Z.mul r₁' r₂'))) r₁' := by
            rw [SL2Z_inv_mul_rev, ← SL2Z_mul_assoc, SL2Z_mul_assoc, SL2Z_inv_mul, SL2Z_mul_one]
          rw [hrel]
          exact inGamma0_mul (inGamma0_of_dvd hKM hδr) (hR₁.1 r₁' hr₁')
        have heq2 : r₂' = r₂ := huniq₂ r₂' ⟨hr₂', hδ₂'⟩
        subst heq2
        have hδ₁' : InGamma0 M (SL2Z.mul (SL2Z.mul δ (SL2Z.inv r₂')) (SL2Z.inv r₁')) := by
          rwa [SL2Z_inv_mul_rev, ← SL2Z_mul_assoc] at hδr
        have heq1 : r₁' = r₁ := huniq₁ r₁' ⟨hr₁', hδ₁'⟩
        subst heq1
        rfl
    · intro k f z hz
      unfold traceOp
      have h1 : R₂.map (fun r₂ => slash k (fun w => (R₁.map (fun r₁ => slash k f r₁ w)).sum) r₂ z) =
          R₂.map (fun r₂ => (R₁.map (fun r₁ => slash k f (SL2Z.mul r₁ r₂) z)).sum) := by
        apply List.map_congr_left
        intro r₂ _
        have hfn : (fun w => (R₁.map (fun r₁ => slash k f r₁ w)).sum) =
            fun w => ((R₁.map (fun r₁ => slash k f r₁)).map (fun F => F w)).sum := by
          ext w; simp [List.map_map, Function.comp_def]
        rw [hfn, slash_list_sum]
        simp only [List.map_map, Function.comp_def]
        congr 1
        apply List.map_congr_left
        intro r₁ _
        exact (slash_mul k f r₁ r₂ hz).symm
      rw [h1, list_sum_swap]
      dsimp only [R₁₂]
      rw [List.map_flatMap, list_sum_flatMap]
      congr 1
      apply List.map_congr_left
      intro r₁ _
      simp [List.map_map, Function.comp_def]

private lemma part2 (N M : ℕ) (_hNM : N ∣ M) (R₁ R₂ : List SL2Z)
    (hR₁ : IsRightTransversal M N R₁) (hR₂ : IsRightTransversal M N R₂) :
    R₁.length = R₂.length ∧
    ∀ (k : ℤ) (f : ℂ → ℂ), IsWeightKInvariant k M f →
      ∀ z : ℂ, 0 < z.im → traceOp k R₁ f z = traceOp k R₂ f z := by
  have hshift := traceOp_transversal_shift hR₁ hR₂ (inGamma0_one N)
  refine ⟨hshift.1, ?_⟩
  intro k f hf z hz
  unfold traceOp
  rw [list_map_sum_eq_finset_sum R₁ hR₁.2.1 (fun r => slash k f r z),
    list_map_sum_eq_finset_sum R₂ hR₂.2.1 (fun r => slash k f r z)]
  have heq := hshift.2 k f hf z hz
  simpa [SL2Z_mul_one] using heq

private lemma part3 (N M : ℕ) (hNM : N ∣ M) (R : List SL2Z)
    (hR : IsRightTransversal M N R) (hlen : 2 ≤ R.length) :
    ∃ (f g : ℂ → ℂ), IsWeightKInvariant 0 M f ∧ IsWeightKInvariant 0 M g ∧
      ∀ z : ℂ, 0 < z.im →
        traceOp 0 R (fun w => f w * g w) z ≠ traceOp 0 R f z * traceOp 0 R g z := by
  refine ⟨fun _ => 1, fun _ => 1, ?_, ?_, ?_⟩
  · intro g _ z _; simp [slash]
  · intro g _ z _; simp [slash]
  · intro z hz
    have hinvN : IsWeightKInvariant 0 N (fun _ => 1) := fun g _ w _ => by simp [slash]
    have h1 : traceOp 0 R (fun _ => 1) z = (R.length : ℂ) := by
      have := (part1 N M hNM R hR).2.1 0 (fun _ => 1) hinvN z hz
      simpa using this
    have hprod : (fun w : ℂ => (1 : ℂ) * 1) = fun _ => 1 := by ext w; ring
    rw [hprod, h1]
    intro heq
    have hre := congrArg Complex.re heq
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hre
    have hlenR : (2 : ℝ) ≤ (R.length : ℝ) := by exact_mod_cast hlen
    nlinarith

private lemma canonicalPrimeTransversal_eq (p : ℕ) :
    canonicalPrimeTransversal p =
      SL2Z.one :: (List.range p).map (fun j : ℕ => SL2Z.mul SL2Z.S (SL2Z.Tpow (j : ℤ))) := by
  unfold canonicalPrimeTransversal
  congr 1
  change (List.flatMap (fun a : ℕ => [(a : ℤ)]) (List.range p)).map
      (fun j => SL2Z.mul SL2Z.S (SL2Z.Tpow j)) =
      (List.range p).map (fun j : ℕ => SL2Z.mul SL2Z.S (SL2Z.Tpow (j : ℤ)))
  induction List.range p with
  | nil => rfl
  | cons a l ih => simp [ih]

private lemma part4 (p : ℕ) (hp : Nat.Prime p) :
    IsRightTransversal p 1 (canonicalPrimeTransversal p) ∧
    (canonicalPrimeTransversal p).length = p + 1 ∧
    ∀ (k : ℤ) (f : ℂ → ℂ) (z : ℂ), 0 < z.im →
      traceOp k (canonicalPrimeTransversal p) f z =
        f z + ∑ j ∈ Finset.range p, frickeAlg k p f ((z + (j : ℂ)) / (p : ℂ)) := by
  have hp_pos : 0 < p := hp.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp_pos)
  have hST_c : ∀ j : ℤ, (SL2Z.mul SL2Z.S (SL2Z.Tpow j)).c = 1 := fun j => by
    dsimp only [SL2Z.mul, SL2Z.S, SL2Z.Tpow]; ring
  have hST_d : ∀ j : ℤ, (SL2Z.mul SL2Z.S (SL2Z.Tpow j)).d = j := fun j => by
    dsimp only [SL2Z.mul, SL2Z.S, SL2Z.Tpow]; ring
  have hnodup : (canonicalPrimeTransversal p).Nodup := by
    rw [canonicalPrimeTransversal_eq, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨j, _, heq⟩
      have hc := congrArg SL2Z.c heq
      rw [hST_c] at hc
      dsimp only [SL2Z.one] at hc
      omega
    · refine List.nodup_range.map_on ?_
      intro j₁ _ j₂ _ heq
      have hd := congrArg SL2Z.d heq
      rw [hST_d, hST_d] at hd
      exact_mod_cast hd
  have htrans : IsRightTransversal p 1 (canonicalPrimeTransversal p) := by
    refine ⟨fun _ _ => one_dvd _, hnodup, ?_⟩
    intro δ _
    by_cases hdiv : (p : ℤ) ∣ δ.c
    · refine ⟨SL2Z.one, ⟨by rw [canonicalPrimeTransversal_eq]; exact List.mem_cons_self .., ?_⟩, ?_⟩
      · rw [show SL2Z.inv SL2Z.one = SL2Z.one by apply SL2Z_ext <;> simp [SL2Z.inv, SL2Z.one],
          SL2Z_mul_one]
        exact hdiv
      · intro r ⟨hr, hγ⟩
        rw [canonicalPrimeTransversal_eq, List.mem_cons] at hr
        rcases hr with rfl | hr_tail
        · rfl
        · rw [List.mem_map] at hr_tail
          rcases hr_tail with ⟨j, _, rfl⟩
          have hc_eq : (SL2Z.mul δ (SL2Z.inv (SL2Z.mul SL2Z.S (SL2Z.Tpow (j : ℤ))))).c =
              δ.c * (j : ℤ) - δ.d := by
            dsimp only [SL2Z.mul, SL2Z.inv, SL2Z.S, SL2Z.Tpow]; ring
          dsimp only [InGamma0] at hγ
          rw [hc_eq] at hγ
          have hpd : (p : ℤ) ∣ δ.d := by
            have h1 := dvd_sub (dvd_mul_of_dvd_left hdiv (j : ℤ)) hγ
            simpa using h1
          have hp1 : (p : ℤ) ∣ 1 := by
            rw [← δ.det_eq]
            exact dvd_sub (dvd_mul_of_dvd_right hpd _) (dvd_mul_of_dvd_right hdiv _)
          have hp_le : p ≤ 1 := Int.ofNat_dvd.mp hp1 |> Nat.le_of_dvd Nat.one_pos
          exact absurd hp_le (not_le_of_gt hp.one_lt)
    · have hndvd_nat : ¬ p ∣ δ.c.natAbs := fun h => hdiv (Int.ofNat_dvd_left.mpr h)
      have hcop_nat : Nat.Coprime p δ.c.natAbs := hp.coprime_iff_not_dvd.mpr hndvd_nat
      have hgcd_one : Int.gcd (p : ℤ) δ.c = 1 := by
        simpa [Int.gcd] using hcop_nat
      have hbez : (1 : ℤ) = (p : ℤ) * Int.gcdA (p : ℤ) δ.c + δ.c * Int.gcdB (p : ℤ) δ.c := by
        have := Int.gcd_eq_gcd_ab (p : ℤ) δ.c
        rw [hgcd_one] at this
        simpa using this
      let u : ℤ := Int.gcdA (p : ℤ) δ.c
      let v : ℤ := Int.gcdB (p : ℤ) δ.c
      let j_int : ℤ := (v * δ.d) % (p : ℤ)
      have hj_nn : 0 ≤ j_int := Int.emod_nonneg _ (by exact_mod_cast ne_of_gt hp_pos)
      have hj_lt : j_int < (p : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hp_pos)
      let j : ℕ := j_int.toNat
      have hj_coe : (j : ℤ) = j_int := Int.toNat_of_nonneg hj_nn
      have hj_range : j < p := by omega
      have hcong : (p : ℤ) ∣ δ.c * (j : ℤ) - δ.d := by
        have hmod : (p : ℤ) ∣ v * δ.d - j_int := by
          refine ⟨(v * δ.d) / (p : ℤ), ?_⟩
          have := Int.mul_ediv_add_emod (v * δ.d) (p : ℤ)
          dsimp only [j_int]
          linarith
        have hbez_d : (p : ℤ) * u * δ.d + δ.c * (v * δ.d) = δ.d := by
          have := congrArg (fun x => x * δ.d) hbez
          dsimp only [u, v]
          linarith
        have h1 : δ.c * (j : ℤ) - δ.d =
            -δ.c * (v * δ.d - j_int) - (p : ℤ) * (u * δ.d) := by
          rw [hj_coe]
          linarith
        rw [h1]
        exact dvd_sub (dvd_mul_of_dvd_right hmod _) (dvd_mul_right _ _)
      refine ⟨SL2Z.mul SL2Z.S (SL2Z.Tpow (j : ℤ)), ⟨?_, ?_⟩, ?_⟩
      · rw [canonicalPrimeTransversal_eq]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj_range, rfl⟩)
      · dsimp only [InGamma0]
        have hc_eq : (SL2Z.mul δ (SL2Z.inv (SL2Z.mul SL2Z.S (SL2Z.Tpow (j : ℤ))))).c =
            δ.c * (j : ℤ) - δ.d := by
          dsimp only [SL2Z.mul, SL2Z.inv, SL2Z.S, SL2Z.Tpow]; ring
        rw [hc_eq]
        exact hcong
      · intro r ⟨hr, hγ⟩
        rw [canonicalPrimeTransversal_eq, List.mem_cons] at hr
        rcases hr with rfl | hr_tail
        · rw [show SL2Z.inv SL2Z.one = SL2Z.one by apply SL2Z_ext <;> simp [SL2Z.inv, SL2Z.one],
            SL2Z_mul_one] at hγ
          exact absurd hγ hdiv
        · rw [List.mem_map] at hr_tail
          rcases hr_tail with ⟨j', hj', rfl⟩
          have hj'_lt : j' < p := List.mem_range.mp hj'
          have hc_eq : (SL2Z.mul δ (SL2Z.inv (SL2Z.mul SL2Z.S (SL2Z.Tpow (j' : ℤ))))).c =
              δ.c * (j' : ℤ) - δ.d := by
            dsimp only [SL2Z.mul, SL2Z.inv, SL2Z.S, SL2Z.Tpow]; ring
          dsimp only [InGamma0] at hγ
          rw [hc_eq] at hγ
          have hdiff : (p : ℤ) ∣ δ.c * ((j' : ℤ) - (j : ℤ)) := by
            have := dvd_sub hγ hcong
            rw [show δ.c * ((j' : ℤ) - (j : ℤ)) = (δ.c * (j' : ℤ) - δ.d) - (δ.c * (j : ℤ) - δ.d) by ring]
            exact this
          have hdiff_nat : p ∣ δ.c.natAbs * ((j' : ℤ) - (j : ℤ)).natAbs := by
            rw [← Int.natAbs_mul]
            exact Int.ofNat_dvd_left.mp hdiff
          have hp_div_nat : p ∣ ((j' : ℤ) - (j : ℤ)).natAbs :=
            (hp.dvd_mul.mp hdiff_nat).resolve_left hndvd_nat
          have hp_div : (p : ℤ) ∣ (j' : ℤ) - (j : ℤ) := Int.ofNat_dvd_left.mpr hp_div_nat
          rcases hp_div with ⟨q, hq⟩
          have hq0 : q = 0 := by nlinarith
          rw [hq0, mul_zero] at hq
          have hjj : j' = j := by omega
          rw [hjj]
  refine ⟨htrans, ?_, ?_⟩
  · rw [canonicalPrimeTransversal_eq]; simp
  · intro k f z hz
    unfold traceOp
    rw [canonicalPrimeTransversal_eq]
    simp only [List.map_cons, List.sum_cons, slash_one, List.map_map]
    congr 1
    have hsum_range : ∀ (n : ℕ) (F : ℕ → ℂ),
        ((List.range n).map F).sum = ∑ j ∈ Finset.range n, F j := by
      intro n F
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih, Finset.sum_range_succ]
    rw [hsum_range]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [Function.comp, frickeAlg]
    have hmul : (p : ℂ) * ((z + (j : ℂ)) / (p : ℂ)) = z + (j : ℂ) := by
      field_simp [hp_ne]
    rw [hmul, slash_mul k f SL2Z.S (SL2Z.Tpow (j : ℤ)) hz]
    dsimp only [slash, jFactor, mobius, SL2Z.Tpow]
    simp

private lemma sum_root_of_unity (p n : ℕ) (hp : 0 < p) :
    (∑ j ∈ Finset.range p,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (j : ℂ) / (p : ℂ))) =
    if p ∣ n then (p : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (p : ℂ))
  have hpow : ∀ j : ℕ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (j : ℂ) / (p : ℂ)) = ζ ^ j := by
    intro j
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
  split_ifs with hdvd
  · rcases hdvd with ⟨m, rfl⟩
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((p * m : ℕ) : ℂ) / (p : ℂ) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp [hp_ne]
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    simp [hζ1]
  · have hζ_ne : ζ ≠ 1 := by
      intro hζ1
      have hθ : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (p : ℂ) =
          (((2 * Real.pi * (n : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      dsimp only [ζ] at hζ1
      rw [hθ, Complex.exp_mul_I] at hζ1
      have hre := congrArg Complex.re hζ1
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, Complex.one_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul] at hre
      rw [Real.cos_eq_one_iff] at hre
      rcases hre with ⟨k, hk⟩
      have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
      have hp_pos_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
      have hkp : (k : ℝ) * (p : ℝ) = (n : ℝ) := by
        have hmul := congrArg (fun x => x * (p : ℝ)) hk
        have hp_ne_r : (p : ℝ) ≠ 0 := ne_of_gt hp_pos_r
        have h2pi_ne : 2 * Real.pi ≠ 0 := ne_of_gt h2pi_pos
        field_simp [hp_ne_r, h2pi_ne] at hmul
        exact hmul
      have hnp_int : (n : ℤ) = k * (p : ℤ) := by exact_mod_cast hkp.symm
      have hdvd_int : (p : ℤ) ∣ (n : ℤ) := ⟨k, by linarith⟩
      exact hdvd (Int.ofNat_dvd.mp hdvd_int)
    have hζp : ζ ^ p = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (p : ℂ)) =
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp [hp_ne]
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    have hgeom := geom_sum_mul ζ p
    rw [hζp, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

private lemma part5 (p : ℕ) (hp : Nat.Prime p) (k : ℤ) (L : ℕ)
    (a b : ℕ → ℂ) (f : ℂ → ℂ)
    (hf : ∀ z : ℂ, 0 < z.im → f z = ∑ n ∈ Finset.range (L + 1), a n * fourierMode n z)
    (hW : ∀ z : ℂ, 0 < z.im →
      frickeAlg k p f z = ∑ n ∈ Finset.range (p * L + 1), b n * fourierMode n z) :
    ∀ z : ℂ, 0 < z.im →
      traceOp k (canonicalPrimeTransversal p) f z =
        ∑ m ∈ Finset.range (L + 1), (a m + (p : ℂ) * b (p * m)) * fourierMode m z := by
  intro z hz
  have hp_pos : 0 < p := hp.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp_pos)
  rw [(part4 p hp).2.2 k f z hz, hf z hz]
  have him_div : ∀ j : ℕ, 0 < ((z + (j : ℂ)) / (p : ℂ)).im := by
    intro j
    rw [← Complex.ofReal_natCast p, Complex.div_ofReal_im]
    simp only [Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos hz (Nat.cast_pos.mpr hp_pos)
  have hfricke_sum :
      (∑ j ∈ Finset.range p, frickeAlg k p f ((z + (j : ℂ)) / (p : ℂ))) =
      ∑ m ∈ Finset.range (L + 1), (p : ℂ) * b (p * m) * fourierMode m z := by
    have h1 : (∑ j ∈ Finset.range p, frickeAlg k p f ((z + (j : ℂ)) / (p : ℂ))) =
        ∑ j ∈ Finset.range p, ∑ n ∈ Finset.range (p * L + 1),
          b n * fourierMode n ((z + (j : ℂ)) / (p : ℂ)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact hW ((z + (j : ℂ)) / (p : ℂ)) (him_div j)
    rw [h1, Finset.sum_comm]
    have hinner : ∀ n ∈ Finset.range (p * L + 1),
        (∑ j ∈ Finset.range p, b n * fourierMode n ((z + (j : ℂ)) / (p : ℂ))) =
        if p ∣ n then b n * fourierMode n (z / (p : ℂ)) * (p : ℂ) else 0 := by
      intro n _
      have hsplit : ∀ j : ℕ,
          b n * fourierMode n ((z + (j : ℂ)) / (p : ℂ)) =
          (b n * fourierMode n (z / (p : ℂ))) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (j : ℂ) / (p : ℂ)) := by
        intro j
        dsimp only [fourierMode]
        rw [mul_assoc (b n), ← Complex.exp_add]
        congr 2
        ring
      simp_rw [hsplit]
      rw [← Finset.mul_sum, sum_root_of_unity p n hp_pos]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    refine Finset.sum_nbij (fun n => n / p) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      rw [Finset.mem_range]
      rcases hn.2 with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left m hp_pos]
      have : p * m ≤ p * L := Nat.lt_succ_iff.mp hn.1
      have : m ≤ L := Nat.le_of_mul_le_mul_left this hp_pos
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
      rcases hn₁.2 with ⟨m₁, rfl⟩
      rcases hn₂.2 with ⟨m₂, rfl⟩
      dsimp only at heq
      rw [Nat.mul_div_cancel_left m₁ hp_pos, Nat.mul_div_cancel_left m₂ hp_pos] at heq
      rw [heq]
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_range] at hm
      refine ⟨p * m, ?_, Nat.mul_div_cancel_left m hp_pos⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, dvd_mul_right p m⟩
      have hml : m ≤ L := Nat.lt_succ_iff.mp hm
      have : p * m ≤ p * L := Nat.mul_le_mul_left p hml
      omega
    · intro n hn
      rw [Finset.mem_filter] at hn
      rcases hn.2 with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left m hp_pos]
      have hmode : fourierMode (p * m) (z / (p : ℂ)) = fourierMode m z := by
        dsimp only [fourierMode]
        congr 1
        push_cast
        field_simp [hp_ne]
      rw [hmode]
      ring
  rw [hfricke_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring

private theorem main_proved : type_of% @OMA.S_mo_319191.main :=
  ⟨part1, part2, part3, part4, part5⟩

end

end OMA.P_mo_319191

theorem OMA.solution : type_of% @OMA.S_mo_319191.main :=
  OMA.P_mo_319191.main_proved
