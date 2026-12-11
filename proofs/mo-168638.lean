import OMAStatements.S_mo_168638

namespace OMA.P_mo_168638

open MvPolynomial OMA.S_mo_168638

/-! ### Section 1: Module monomial orders, leading monomials, and spanning theorem -/

private lemma modMonomialLt_irrefl {n r : ℕ} (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
    (a : (Fin n →₀ ℕ) × Fin r) : ¬ modMonomialLt m kind a a := by
  cases kind with
  | pot =>
    rintro (h | ⟨_, h⟩)
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h
  | top =>
    rintro (h | ⟨_, h⟩)
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h

private lemma modMonomialLt_trans {n r : ℕ} (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
    {a b c : (Fin n →₀ ℕ) × Fin r}
    (hab : modMonomialLt m kind a b) (hbc : modMonomialLt m kind b c) :
    modMonomialLt m kind a c := by
  cases kind with
  | pot =>
    rcases hab with h1 | ⟨he1, h1⟩ <;> rcases hbc with h2 | ⟨he2, h2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, lt_trans h1 h2⟩
  | top =>
    rcases hab with h1 | ⟨he1, h1⟩ <;> rcases hbc with h2 | ⟨he2, h2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, lt_trans h1 h2⟩

private lemma modMonomialLt_trichotomous {n r : ℕ} (m : MonomialOrder (Fin n))
    (kind : ModuleOrderKind) (a b : (Fin n →₀ ℕ) × Fin r) :
    modMonomialLt m kind a b ∨ a = b ∨ modMonomialLt m kind b a := by
  cases kind with
  | pot =>
    rcases lt_trichotomy a.2 b.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy (m.toSyn a.1) (m.toSyn b.1) with h' | h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inl (Prod.ext (m.toSyn.injective h') h))
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h'⟩))
    · exact Or.inr (Or.inr (Or.inl h))
  | top =>
    rcases lt_trichotomy (m.toSyn a.1) (m.toSyn b.1) with h | h | h
    · exact Or.inl (Or.inl h)
    · have ha : a.1 = b.1 := m.toSyn.injective h
      rcases lt_trichotomy a.2 b.2 with h' | h' | h'
      · exact Or.inl (Or.inr ⟨ha, h'⟩)
      · exact Or.inr (Or.inl (Prod.ext ha h'))
      · exact Or.inr (Or.inr (Or.inr ⟨ha.symm, h'⟩))
    · exact Or.inr (Or.inr (Or.inl h))

private lemma modMonomialLe_trans {n r : ℕ} (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
    {a b c : (Fin n →₀ ℕ) × Fin r}
    (hab : modMonomialLe m kind a b) (hbc : modMonomialLe m kind b c) :
    modMonomialLe m kind a c := by
  rcases hab with h1 | rfl
  · rcases hbc with h2 | rfl
    · exact Or.inl (modMonomialLt_trans m kind h1 h2)
    · exact Or.inl h1
  · exact hbc

private lemma not_modMonomialLt_of_le {n r : ℕ} (m : MonomialOrder (Fin n))
    (kind : ModuleOrderKind) {a b : (Fin n →₀ ℕ) × Fin r}
    (hab : modMonomialLe m kind a b) : ¬ modMonomialLt m kind b a := by
  intro hba
  rcases hab with h | rfl
  · exact modMonomialLt_irrefl m kind a (modMonomialLt_trans m kind h hba)
  · exact modMonomialLt_irrefl m kind a hba

private lemma wf_modMonomialLt {n : ℕ} (r : ℕ) (m : MonomialOrder (Fin n))
    (kind : ModuleOrderKind) :
    WellFounded (modMonomialLt (r := r) m kind) := by
  cases kind with
  | pot =>
    let f : (Fin n →₀ ℕ) × Fin r → Fin r × m.syn := fun a => (a.2, m.toSyn a.1)
    have hsub : Subrelation (modMonomialLt (r := r) m .pot)
        (InvImage (Prod.Lex (· < ·) (· < ·)) f) := by
      intro a b h
      rcases h with h1 | ⟨h1, h2⟩
      · exact Prod.Lex.left _ _ h1
      · change Prod.Lex (· < ·) (· < ·) (a.2, m.toSyn a.1) (b.2, m.toSyn b.1)
        rw [h1]
        exact Prod.Lex.right _ h2
    exact hsub.wf (InvImage.wf f (WellFounded.prod_lex wellFounded_lt m.wellFoundedLT_syn.wf))
  | top =>
    let f : (Fin n →₀ ℕ) × Fin r → m.syn × Fin r := fun a => (m.toSyn a.1, a.2)
    have hsub : Subrelation (modMonomialLt (r := r) m .top)
        (InvImage (Prod.Lex (· < ·) (· < ·)) f) := by
      intro a b h
      rcases h with h1 | ⟨h1, h2⟩
      · exact Prod.Lex.left _ _ h1
      · change Prod.Lex (· < ·) (· < ·) (m.toSyn a.1, a.2) (m.toSyn b.1, b.2)
        rw [h1]
        exact Prod.Lex.right _ h2
    exact hsub.wf (InvImage.wf f (WellFounded.prod_lex m.wellFoundedLT_syn.wf wellFounded_lt))

private lemma modMonomialLe_add_left {n r : ℕ} (m : MonomialOrder (Fin n))
    (kind : ModuleOrderKind) (γ : Fin n →₀ ℕ) {a b : (Fin n →₀ ℕ) × Fin r}
    (hab : modMonomialLe m kind a b) :
    modMonomialLe m kind (γ + a.1, a.2) (γ + b.1, b.2) := by
  have hadd_lt : ∀ α β : Fin n →₀ ℕ, m.toSyn α < m.toSyn β →
      m.toSyn (γ + α) < m.toSyn (γ + β) := by
    intro α β h
    have hle : m.toSyn (γ + α) ≤ m.toSyn (γ + β) := by
      rw [map_add, map_add]
      exact add_le_add_right (le_of_lt h) (m.toSyn γ)
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hαβ : γ + α = γ + β := m.toSyn.injective heq
    have : α = β := add_left_cancel hαβ
    exact ne_of_lt h (congrArg m.toSyn this)
  rcases hab with h | rfl
  · left
    cases kind with
    | pot =>
      rcases h with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, hadd_lt _ _ h2⟩
    | top =>
      rcases h with h1 | ⟨h1, h2⟩
      · exact Or.inl (hadd_lt _ _ h1)
      · exact Or.inr ⟨by rw [h1], h2⟩
  · exact Or.inr rfl

private lemma mem_vecSupport_iff {K : Type*} [CommRing K] {n r : ℕ}
    (v : Fin r → MvPolynomial (Fin n) K) (t : (Fin n →₀ ℕ) × Fin r) :
    t ∈ vecSupport v ↔ (v t.2).coeff t.1 ≠ 0 := by
  classical
  simp only [vecSupport, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    MvPolynomial.mem_support_iff]
  constructor
  · rintro ⟨i, α, hα, hEq⟩
    cases hEq
    exact hα
  · intro h
    exact ⟨t.2, t.1, h, Prod.eta t⟩

private lemma vecSupport_eq_empty_iff {K : Type*} [CommRing K] {n r : ℕ}
    (v : Fin r → MvPolynomial (Fin n) K) :
    vecSupport v = ∅ ↔ v = 0 := by
  constructor
  · intro h
    funext i
    ext α
    by_contra hne
    have hmem : (α, i) ∈ vecSupport v := (mem_vecSupport_iff v (α, i)).mpr hne
    rw [h] at hmem
    exact Finset.notMem_empty _ hmem
  · rintro rfl
    ext t
    simp [mem_vecSupport_iff]

private lemma exists_isModLeadingMonomial {K : Type*} [CommRing K] {n r : ℕ}
    (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
    {v : Fin r → MvPolynomial (Fin n) K} (hv : v ≠ 0) :
    ∃ t, IsModLeadingMonomial m kind v t := by
  have hne : (vecSupport v).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hv ((vecSupport_eq_empty_iff v).mp h)
  suffices h : ∀ (S : Finset ((Fin n →₀ ℕ) × Fin r)), S.Nonempty →
      ∃ t ∈ S, ∀ s ∈ S, modMonomialLe m kind s t from h (vecSupport v) hne
  intro S
  classical
  induction S using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | @insert a S ha ih =>
    intro _
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨a, Finset.mem_singleton_self a, fun s hs => by
        rw [Finset.mem_singleton.mp hs]; exact Or.inr rfl⟩
    · obtain ⟨t, htS, htmax⟩ := ih hSne
      rcases modMonomialLt_trichotomous m kind a t with hlt | heq | hgt
      · refine ⟨t, Finset.mem_insert_of_mem htS, fun s hs => ?_⟩
        rcases Finset.mem_insert.mp hs with rfl | hsS
        · exact Or.inl hlt
        · exact htmax s hsS
      · refine ⟨a, Finset.mem_insert_self a S, fun s hs => ?_⟩
        rcases Finset.mem_insert.mp hs with rfl | hsS
        · exact Or.inr rfl
        · rw [heq]; exact htmax s hsS
      · refine ⟨a, Finset.mem_insert_self a S, fun s hs => ?_⟩
        rcases Finset.mem_insert.mp hs with rfl | hsS
        · exact Or.inr rfl
        · exact modMonomialLe_trans m kind (htmax s hsS) (Or.inl hgt)

private lemma span_eq_of_leading_div {K : Type*} [Field K] {n r : ℕ}
    (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
    (M : Submodule (MvPolynomial (Fin n) K) (Fin r → MvPolynomial (Fin n) K))
    (G : Finset (Fin r → MvPolynomial (Fin n) K))
    (hGsub : (↑G : Set (Fin r → MvPolynomial (Fin n) K)) ⊆ (M : Set _))
    (hGdiv : ∀ v ∈ M, ∀ tv, IsModLeadingMonomial m kind v tv →
      ∃ g ∈ G, ∃ tg, IsModLeadingMonomial m kind g tg ∧ modMonomialDvd tg tv) :
    Submodule.span (MvPolynomial (Fin n) K) (↑G : Set _) = M := by
  apply le_antisymm (Submodule.span_le.mpr hGsub)
  have hmem : ∀ (tv : (Fin n →₀ ℕ) × Fin r) (v : Fin r → MvPolynomial (Fin n) K),
      v ∈ M → IsModLeadingMonomial m kind v tv →
      v ∈ Submodule.span (MvPolynomial (Fin n) K) (↑G : Set _) := by
    intro tv
    induction tv using (wf_modMonomialLt r m kind).induction with
    | h tv ih =>
    intro v hvM htv
    obtain ⟨g, hgG, tg, htg, hcomp, hle⟩ := hGdiv v hvM tv htv
    have hgCoeffNe : (g tg.2).coeff tg.1 ≠ 0 := (mem_vecSupport_iff g tg).mp htg.1
    let c : K := (v tv.2).coeff tv.1 * ((g tg.2).coeff tg.1)⁻¹
    let q : MvPolynomial (Fin n) K := MvPolynomial.monomial (tv.1 - tg.1) c
    let v' : Fin r → MvPolynomial (Fin n) K := v - q • g
    have hv'M : v' ∈ M := M.sub_mem hvM (M.smul_mem q (hGsub hgG))
    have hcoeff_qg : ∀ (j : Fin r) (δ : Fin n →₀ ℕ),
        (q * g j).coeff δ =
          if tv.1 - tg.1 ≤ δ then c * (g j).coeff (δ - (tv.1 - tg.1)) else 0 := by
      intro j δ
      rw [MvPolynomial.coeff_monomial_mul']
    have hv'_lt : ∀ s ∈ vecSupport v', modMonomialLt m kind s tv := by
      intro s hs
      have hsne : (v' s.2).coeff s.1 ≠ 0 := (mem_vecSupport_iff v' s).mp hs
      have hsub_ne : (v s.2).coeff s.1 - (q * g s.2).coeff s.1 ≠ 0 := by
        simpa [v', MvPolynomial.coeff_sub] using hsne
      rcases modMonomialLt_trichotomous m kind s tv with hlt | heq | hgt
      · exact hlt
      · exfalso
        rw [heq] at hsub_ne
        have hadd : tv.1 - tg.1 + tg.1 = tv.1 := tsub_add_cancel_of_le hle
        have hle' : tv.1 - tg.1 ≤ tv.1 := tsub_le_self
        have hdiff : tv.1 - (tv.1 - tg.1) = tg.1 := by
          ext k
          have hk : tg.1 k ≤ tv.1 k := hle k
          simp only [Finsupp.tsub_apply]
          omega
        rw [hcoeff_qg, if_pos hle', hdiff, ← hcomp] at hsub_ne
        have hcancel : c * (g tg.2).coeff tg.1 = (v tv.2).coeff tv.1 := by
          simp only [c]
          rw [mul_assoc, inv_mul_cancel₀ hgCoeffNe, mul_one]
        rw [hcancel, hcomp, sub_self] at hsub_ne
        exact hsub_ne rfl
      · exfalso
        have hv_zero : (v s.2).coeff s.1 = 0 := by
          by_contra hvn
          have hsmem : s ∈ vecSupport v := (mem_vecSupport_iff v s).mpr hvn
          exact not_modMonomialLt_of_le m kind (htv.2 s hsmem) hgt
        rw [hv_zero, zero_sub, neg_ne_zero, hcoeff_qg] at hsub_ne
        split_ifs at hsub_ne with hle'
        · have hgne : (g s.2).coeff (s.1 - (tv.1 - tg.1)) ≠ 0 := right_ne_zero_of_mul hsub_ne
          have hmemg : (s.1 - (tv.1 - tg.1), s.2) ∈ vecSupport g :=
            (mem_vecSupport_iff g _).mpr hgne
          have hle_g := htg.2 _ hmemg
          have hle_shift := modMonomialLe_add_left m kind (tv.1 - tg.1) hle_g
          have h1 : tv.1 - tg.1 + (s.1 - (tv.1 - tg.1)) = s.1 := add_tsub_cancel_of_le hle'
          have h2 : tv.1 - tg.1 + tg.1 = tv.1 := tsub_add_cancel_of_le hle
          rw [h1, h2, hcomp] at hle_shift
          exact not_modMonomialLt_of_le m kind hle_shift hgt
        · exact hsub_ne rfl
    have hv'span : v' ∈ Submodule.span (MvPolynomial (Fin n) K) (↑G : Set _) := by
      by_cases hv'0 : v' = 0
      · rw [hv'0]; exact Submodule.zero_mem _
      · obtain ⟨tv', htv'⟩ := exists_isModLeadingMonomial m kind hv'0
        exact ih tv' (hv'_lt tv' htv'.1) v' hv'M htv'
    have hv_eq : v = v' + q • g := by
      simp [v']
    rw [hv_eq]
    exact Submodule.add_mem _ hv'span (Submodule.smul_mem _ q (Submodule.subset_span hgG))
  intro v hvM
  by_cases hv0 : v = 0
  · subst hv0; exact Submodule.zero_mem _
  · obtain ⟨tv, htv⟩ := exists_isModLeadingMonomial m kind hv0
    exact hmem tv v hvM htv

/-! ### Section 2: Splitting `Fin (n + r) →₀ ℕ` and lifting `MonomialOrder` -/

private noncomputable def splitX {n r : ℕ} (γ : Fin (n + r) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun i => γ (Fin.castAdd r i)) (fun _ _ => Finset.mem_univ _)

private noncomputable def splitY {n r : ℕ} (γ : Fin (n + r) →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun j => γ (Fin.natAdd n j)) (fun _ _ => Finset.mem_univ _)

private def yDeg {r : ℕ} (v : Fin r →₀ ℕ) : ℕ :=
  ∑ j : Fin r, v j

private lemma splitX_apply {n r : ℕ} (γ : Fin (n + r) →₀ ℕ) (i : Fin n) :
    splitX γ i = γ (Fin.castAdd r i) := rfl

private lemma splitY_apply {n r : ℕ} (γ : Fin (n + r) →₀ ℕ) (j : Fin r) :
    splitY γ j = γ (Fin.natAdd n j) := rfl

private lemma splitX_add {n r : ℕ} (a b : Fin (n + r) →₀ ℕ) :
    splitX (a + b) = splitX a + splitX b := by
  ext i; simp [splitX_apply]

private lemma splitY_add {n r : ℕ} (a b : Fin (n + r) →₀ ℕ) :
    splitY (a + b) = splitY a + splitY b := by
  ext j; simp [splitY_apply]

private lemma splitX_mono {n r : ℕ} {a b : Fin (n + r) →₀ ℕ} (h : a ≤ b) :
    splitX a ≤ splitX b := fun i => h (Fin.castAdd r i)

private lemma splitY_mono {n r : ℕ} {a b : Fin (n + r) →₀ ℕ} (h : a ≤ b) :
    splitY a ≤ splitY b := fun j => h (Fin.natAdd n j)

private lemma split_ext {n r : ℕ} {a b : Fin (n + r) →₀ ℕ}
    (hx : splitX a = splitX b) (hy : splitY a = splitY b) : a = b := by
  ext k
  refine Fin.addCases ?_ ?_ k
  · intro i
    have := congrArg (fun f : Fin n →₀ ℕ => f i) hx
    simpa [splitX_apply] using this
  · intro j
    have := congrArg (fun f : Fin r →₀ ℕ => f j) hy
    simpa [splitY_apply] using this

private lemma yDeg_add {r : ℕ} (u v : Fin r →₀ ℕ) : yDeg (u + v) = yDeg u + yDeg v := by
  simp [yDeg, Finset.sum_add_distrib]

private lemma yDeg_mono {r : ℕ} {u v : Fin r →₀ ℕ} (h : u ≤ v) : yDeg u ≤ yDeg v :=
  Finset.sum_le_sum fun j _ => h j

private lemma yDeg_eq_zero_iff {r : ℕ} (u : Fin r →₀ ℕ) : yDeg u = 0 ↔ u = 0 := by
  simp only [yDeg, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
  constructor
  · intro h; ext j; exact h j
  · rintro rfl j; rfl

private lemma yDeg_eq_one_iff {r : ℕ} (u : Fin r →₀ ℕ) :
    yDeg u = 1 ↔ ∃ j : Fin r, u = Finsupp.single j 1 := by
  constructor
  · intro h
    have hne : ∃ j : Fin r, u j ≠ 0 := by
      by_contra hall
      push Not at hall
      have : yDeg u = 0 := by simp [yDeg, hall]
      omega
    obtain ⟨j, hj⟩ := hne
    refine ⟨j, ?_⟩
    have hsum : u j + ∑ k ∈ Finset.univ.erase j, u k = 1 := by
      rw [Finset.add_sum_erase Finset.univ (fun k => u k) (Finset.mem_univ j)]
      exact h
    have huj : u j = 1 := by omega
    have hrest : ∑ k ∈ Finset.univ.erase j, u k = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at hrest
    ext k
    by_cases hkj : k = j
    · subst hkj; simp [huj]
    · simp [Finsupp.single_eq_of_ne hkj, hrest k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)]
  · rintro ⟨j, rfl⟩
    simp [yDeg]

private def yLexLt {r : ℕ} (u v : Fin r →₀ ℕ) : Prop :=
  ∃ j : Fin r, u j < v j ∧ ∀ k : Fin r, j < k → u k = v k

private lemma yLexLt_irrefl {r : ℕ} (u : Fin r →₀ ℕ) : ¬ yLexLt u u := by
  rintro ⟨j, hj, _⟩
  exact lt_irrefl _ hj

private lemma yLexLt_trans {r : ℕ} {u v w : Fin r →₀ ℕ}
    (h1 : yLexLt u v) (h2 : yLexLt v w) : yLexLt u w := by
  obtain ⟨j1, hj1, he1⟩ := h1
  obtain ⟨j2, hj2, he2⟩ := h2
  rcases lt_trichotomy j1 j2 with hlt | heq | hgt
  · refine ⟨j2, ?_, fun k hk => (he1 k (lt_trans hlt hk)).trans (he2 k hk)⟩
    rw [he1 j2 hlt]; exact hj2
  · subst heq
    exact ⟨j1, lt_trans hj1 hj2, fun k hk => (he1 k hk).trans (he2 k hk)⟩
  · refine ⟨j1, ?_, fun k hk => (he1 k hk).trans (he2 k (lt_trans hgt hk))⟩
    rw [← he2 j1 hgt]; exact hj1

private lemma yLexLt_trichotomous {r : ℕ} (u v : Fin r →₀ ℕ) :
    yLexLt u v ∨ u = v ∨ yLexLt v u := by
  by_cases huv : u = v
  · exact Or.inr (Or.inl huv)
  · let D : Finset (Fin r) := Finset.univ.filter fun j => u j ≠ v j
    have hDne : D.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply huv
      ext j
      by_contra hne
      have : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      rw [hempty] at this
      exact Finset.notMem_empty _ this
    let j := D.max' hDne
    have hjD : j ∈ D := Finset.max'_mem D hDne
    have hjne : u j ≠ v j := (Finset.mem_filter.mp hjD).2
    have hgt_eq : ∀ k : Fin r, j < k → u k = v k := by
      intro k hk
      by_contra hkne
      have hkD : k ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkne⟩
      have hkj : k ≤ j := Finset.le_max' D k hkD
      exact not_lt_of_ge hkj hk
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · exact Or.inl ⟨j, hlt, hgt_eq⟩
    · exact Or.inr (Or.inr ⟨j, hgt, fun k hk => (hgt_eq k hk).symm⟩)

private lemma yLexLt_add_left {r : ℕ} (w : Fin r →₀ ℕ) {u v : Fin r →₀ ℕ}
    (h : yLexLt u v) : yLexLt (w + u) (w + v) := by
  obtain ⟨j, hj, he⟩ := h
  refine ⟨j, ?_, fun k hk => ?_⟩
  · simp only [Finsupp.add_apply]; omega
  · simp only [Finsupp.add_apply, he k hk]

private lemma yLexLt_of_le_ne {r : ℕ} {u v : Fin r →₀ ℕ} (hle : u ≤ v) (hne : u ≠ v) :
    yLexLt u v := by
  rcases yLexLt_trichotomous u v with h | h | h
  · exact h
  · exact absurd h hne
  · obtain ⟨j, hj, _⟩ := h
    exact absurd (hle j) (not_le_of_gt hj)

private lemma yLexLt_single_iff {r : ℕ} (i j : Fin r) :
    yLexLt (Finsupp.single i 1) (Finsupp.single j 1) ↔ i < j := by
  constructor
  · rintro ⟨k, hk, he⟩
    by_cases hkj : k = j
    · subst hkj
      by_cases hij : i < k
      · exact hij
      · rcases eq_or_lt_of_le (le_of_not_gt hij) with rfl | hki
        · simp at hk
        · have := he i hki
          simp [Finsupp.single_eq_of_ne (ne_of_gt hki)] at this
    · simp [Finsupp.single_eq_of_ne hkj] at hk
  · intro hij
    refine ⟨j, ?_, fun k hk => ?_⟩
    · simp [Finsupp.single_eq_of_ne (ne_of_gt hij)]
    · simp [Finsupp.single_eq_of_ne (ne_of_gt (lt_trans hij hk)),
        Finsupp.single_eq_of_ne (ne_of_gt hk)]

private lemma wf_yLexLt : ∀ (r : ℕ), WellFounded (@yLexLt r)
  | 0 => ⟨fun u => Acc.intro u fun _ h => by rcases h with ⟨j, _⟩; exact Fin.elim0 j⟩
  | r + 1 => by
    let tail : (Fin (r + 1) →₀ ℕ) → Fin r →₀ ℕ := fun u =>
      Finsupp.onFinset Finset.univ (fun j => u j.castSucc) (fun _ _ => Finset.mem_univ _)
    let f : (Fin (r + 1) →₀ ℕ) → ℕ × (Fin r →₀ ℕ) := fun u => (u (Fin.last r), tail u)
    have hsub : Subrelation (@yLexLt (r + 1)) (InvImage (Prod.Lex (· < ·) (@yLexLt r)) f) := by
      intro u v ⟨j, hj, he⟩
      refine Fin.lastCases ?_ ?_ j hj he
      · intro hlast _
        exact Prod.Lex.left _ _ hlast
      · intro j' hj' he'
        have hlast_eq : u (Fin.last r) = v (Fin.last r) := he' (Fin.last r) (Fin.castSucc_lt_last j')
        change Prod.Lex (· < ·) (@yLexLt r) (u (Fin.last r), tail u) (v (Fin.last r), tail v)
        rw [hlast_eq]
        refine Prod.Lex.right _ ⟨j', hj', fun k hk => ?_⟩
        exact he' k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hk)
    exact hsub.wf (InvImage.wf f (WellFounded.prod_lex wellFounded_lt (wf_yLexLt r)))

private def liftLt {n : ℕ} (r : ℕ) (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
    (a b : Fin (n + r) →₀ ℕ) : Prop :=
  yDeg (splitY a) < yDeg (splitY b) ∨
  (yDeg (splitY a) = yDeg (splitY b) ∧
    match kind with
    | .pot => yLexLt (splitY a) (splitY b) ∨
        (splitY a = splitY b ∧ m.toSyn (splitX a) < m.toSyn (splitX b))
    | .top => m.toSyn (splitX a) < m.toSyn (splitX b) ∨
        (splitX a = splitX b ∧ yLexLt (splitY a) (splitY b)))

private lemma liftLt_irrefl {n : ℕ} (r : ℕ) (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
    (a : Fin (n + r) →₀ ℕ) : ¬ liftLt r m kind a a := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · cases kind with
    | pot =>
      rcases h with h1 | ⟨_, h1⟩
      · exact yLexLt_irrefl _ h1
      · exact lt_irrefl _ h1
    | top =>
      rcases h with h1 | ⟨_, h1⟩
      · exact lt_irrefl _ h1
      · exact yLexLt_irrefl _ h1

private lemma liftLt_trans {n : ℕ} (r : ℕ) (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
    {a b c : Fin (n + r) →₀ ℕ} (h1 : liftLt r m kind a b) (h2 : liftLt r m kind b c) :
    liftLt r m kind a c := by
  rcases h1 with hd1 | ⟨he1, h1⟩ <;> rcases h2 with hd2 | ⟨he2, h2⟩
  · exact Or.inl (lt_trans hd1 hd2)
  · exact Or.inl (he2 ▸ hd1)
  · exact Or.inl (he1.symm ▸ hd2)
  · refine Or.inr ⟨he1.trans he2, ?_⟩
    cases kind with
    | pot =>
      rcases h1 with ha | ⟨ha, hb⟩ <;> rcases h2 with hc | ⟨hc, hd⟩
      · exact Or.inl (yLexLt_trans ha hc)
      · exact Or.inl (hc ▸ ha)
      · exact Or.inl (ha.symm ▸ hc)
      · exact Or.inr ⟨ha.trans hc, lt_trans hb hd⟩
    | top =>
      rcases h1 with ha | ⟨ha, hb⟩ <;> rcases h2 with hc | ⟨hc, hd⟩
      · exact Or.inl (lt_trans ha hc)
      · exact Or.inl (hc ▸ ha)
      · exact Or.inl (ha.symm ▸ hc)
      · exact Or.inr ⟨ha.trans hc, yLexLt_trans hb hd⟩

private lemma liftLt_trichotomous {n : ℕ} (r : ℕ) (m : MonomialOrder (Fin n))
    (kind : ModuleOrderKind) (a b : Fin (n + r) →₀ ℕ) :
    liftLt r m kind a b ∨ a = b ∨ liftLt r m kind b a := by
  rcases lt_trichotomy (yDeg (splitY a)) (yDeg (splitY b)) with hd | hd | hd
  · exact Or.inl (Or.inl hd)
  · cases kind with
    | pot =>
      rcases yLexLt_trichotomous (splitY a) (splitY b) with hy | hy | hy
      · exact Or.inl (Or.inr ⟨hd, Or.inl hy⟩)
      · rcases lt_trichotomy (m.toSyn (splitX a)) (m.toSyn (splitX b)) with hx | hx | hx
        · exact Or.inl (Or.inr ⟨hd, Or.inr ⟨hy, hx⟩⟩)
        · exact Or.inr (Or.inl (split_ext (m.toSyn.injective hx) hy))
        · exact Or.inr (Or.inr (Or.inr ⟨hd.symm, Or.inr ⟨hy.symm, hx⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hd.symm, Or.inl hy⟩))
    | top =>
      rcases lt_trichotomy (m.toSyn (splitX a)) (m.toSyn (splitX b)) with hx | hx | hx
      · exact Or.inl (Or.inr ⟨hd, Or.inl hx⟩)
      · have hx' : splitX a = splitX b := m.toSyn.injective hx
        rcases yLexLt_trichotomous (splitY a) (splitY b) with hy | hy | hy
        · exact Or.inl (Or.inr ⟨hd, Or.inr ⟨hx', hy⟩⟩)
        · exact Or.inr (Or.inl (split_ext hx' hy))
        · exact Or.inr (Or.inr (Or.inr ⟨hd.symm, Or.inr ⟨hx'.symm, hy⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hd.symm, Or.inl hx⟩))
  · exact Or.inr (Or.inr (Or.inl hd))

private lemma liftLt_add_left {n : ℕ} (r : ℕ) (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
    (c : Fin (n + r) →₀ ℕ) {a b : Fin (n + r) →₀ ℕ} (h : liftLt r m kind a b) :
    liftLt r m kind (c + a) (c + b) := by
  have hadd_x : ∀ u v : Fin n →₀ ℕ, m.toSyn u < m.toSyn v →
      m.toSyn (splitX c + u) < m.toSyn (splitX c + v) := by
    intro u v huv
    have hle : m.toSyn (splitX c + u) ≤ m.toSyn (splitX c + v) := by
      rw [map_add, map_add]
      exact add_le_add_right (le_of_lt huv) (m.toSyn (splitX c))
    refine lt_of_le_of_ne hle ?_
    intro heq
    have : u = v := add_left_cancel (m.toSyn.injective heq)
    exact ne_of_lt huv (congrArg m.toSyn this)
  rcases h with hd | ⟨hd, h⟩
  · left
    rw [splitY_add, splitY_add, yDeg_add, yDeg_add]
    omega
  · right
    refine ⟨by rw [splitY_add, splitY_add, yDeg_add, yDeg_add, hd], ?_⟩
    cases kind with
    | pot =>
      rcases h with hy | ⟨hy, hx⟩
      · left; rw [splitY_add, splitY_add]; exact yLexLt_add_left _ hy
      · right; rw [splitY_add, splitY_add, hy, splitX_add, splitX_add]
        exact ⟨rfl, hadd_x _ _ hx⟩
    | top =>
      rcases h with hx | ⟨hx, hy⟩
      · left; rw [splitX_add, splitX_add]; exact hadd_x _ _ hx
      · right; rw [splitX_add, splitX_add, hx, splitY_add, splitY_add]
        exact ⟨rfl, yLexLt_add_left _ hy⟩

private lemma wf_liftLt {n : ℕ} (r : ℕ) (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind) :
    WellFounded (liftLt r m kind) := by
  cases kind with
  | pot =>
    let f : (Fin (n + r) →₀ ℕ) → ℕ × ((Fin r →₀ ℕ) × m.syn) :=
      fun a => (yDeg (splitY a), (splitY a, m.toSyn (splitX a)))
    let R := Prod.Lex (· < · : ℕ → ℕ → Prop) (Prod.Lex (@yLexLt r) (· < · : m.syn → m.syn → Prop))
    have hsub : Subrelation (liftLt r m .pot) (InvImage R f) := by
      intro a b h
      rcases h with hd | ⟨hd, h⟩
      · exact Prod.Lex.left _ _ hd
      · change R (yDeg (splitY a), (splitY a, m.toSyn (splitX a)))
          (yDeg (splitY b), (splitY b, m.toSyn (splitX b)))
        rw [hd]
        refine Prod.Lex.right _ ?_
        rcases h with hy | ⟨hy, hx⟩
        · exact Prod.Lex.left _ _ hy
        · rw [hy]; exact Prod.Lex.right _ hx
    exact hsub.wf (InvImage.wf f (WellFounded.prod_lex wellFounded_lt
      (WellFounded.prod_lex (wf_yLexLt r) m.wellFoundedLT_syn.wf)))
  | top =>
    let f : (Fin (n + r) →₀ ℕ) → ℕ × (m.syn × (Fin r →₀ ℕ)) :=
      fun a => (yDeg (splitY a), (m.toSyn (splitX a), splitY a))
    let R := Prod.Lex (· < · : ℕ → ℕ → Prop) (Prod.Lex (· < · : m.syn → m.syn → Prop) (@yLexLt r))
    have hsub : Subrelation (liftLt r m .top) (InvImage R f) := by
      intro a b h
      rcases h with hd | ⟨hd, h⟩
      · exact Prod.Lex.left _ _ hd
      · change R (yDeg (splitY a), (m.toSyn (splitX a), splitY a))
          (yDeg (splitY b), (m.toSyn (splitX b), splitY b))
        rw [hd]
        refine Prod.Lex.right _ ?_
        rcases h with hx | ⟨hx, hy⟩
        · exact Prod.Lex.left _ _ hx
        · rw [hx]; exact Prod.Lex.right _ hy
    exact hsub.wf (InvImage.wf f (WellFounded.prod_lex wellFounded_lt
      (WellFounded.prod_lex m.wellFoundedLT_syn.wf (wf_yLexLt r))))

private structure LiftSyn (n r : ℕ) (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind) : Type where
  val : Fin (n + r) →₀ ℕ

private lemma LiftSyn.ext {n r : ℕ} {m : MonomialOrder (Fin n)} {kind : ModuleOrderKind}
    {a b : LiftSyn n r m kind} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

private noncomputable instance instAddCommMonoidLiftSyn (n r : ℕ) (m : MonomialOrder (Fin n))
    (kind : ModuleOrderKind) : AddCommMonoid (LiftSyn n r m kind) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  nsmul k a := ⟨k • a.val⟩
  add_assoc a b c := LiftSyn.ext (add_assoc a.val b.val c.val)
  zero_add a := LiftSyn.ext (zero_add a.val)
  add_zero a := LiftSyn.ext (add_zero a.val)
  add_comm a b := LiftSyn.ext (add_comm a.val b.val)
  nsmul_zero a := LiftSyn.ext (zero_smul ℕ a.val)
  nsmul_succ k a := LiftSyn.ext (succ_nsmul a.val k)

private noncomputable instance instLinearOrderLiftSyn (n r : ℕ) (m : MonomialOrder (Fin n))
    (kind : ModuleOrderKind) : LinearOrder (LiftSyn n r m kind) :=
  letI := Classical.decRel (fun a b : LiftSyn n r m kind => liftLt r m kind a.val b.val ∨ a.val = b.val)
  letI := Classical.decRel (fun a b : LiftSyn n r m kind => liftLt r m kind a.val b.val)
  letI := Classical.decEq (LiftSyn n r m kind)
  { le := fun a b => liftLt r m kind a.val b.val ∨ a.val = b.val
    lt := fun a b => liftLt r m kind a.val b.val
    le_refl := fun _ => Or.inr rfl
    le_trans := fun _ _ _ h1 h2 => by
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · exact Or.inl (liftLt_trans r m kind h1 h2)
        · exact Or.inl (h2 ▸ h1)
      · rcases h2 with h2 | h2
        · exact Or.inl (h1.symm ▸ h2)
        · exact Or.inr (h1.trans h2)
    lt_iff_le_not_ge := fun a b => by
      constructor
      · intro h
        refine ⟨Or.inl h, ?_⟩
        rintro (hba | hba)
        · exact liftLt_irrefl r m kind a.val (liftLt_trans r m kind h hba)
        · exact liftLt_irrefl r m kind a.val (hba ▸ h)
      · rintro ⟨h | h, hnot⟩
        · exact h
        · exact absurd (Or.inr h.symm) hnot
    le_antisymm := fun a b h1 h2 => by
      apply LiftSyn.ext
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · exact absurd (liftLt_trans r m kind h1 h2) (liftLt_irrefl r m kind a.val)
        · exact h2.symm
      · exact h1
    le_total := fun a b => by
      rcases liftLt_trichotomous r m kind a.val b.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
    toDecidableLE := Classical.decRel _
    toDecidableEq := Classical.decEq _
    toDecidableLT := Classical.decRel _ }

private instance instIsOrderedAddMonoidLiftSyn (n r : ℕ) (m : MonomialOrder (Fin n))
    (kind : ModuleOrderKind) : IsOrderedAddMonoid (LiftSyn n r m kind) where
  add_le_add_left a b hab c := by
    change liftLt r m kind (a.val + c.val) (b.val + c.val) ∨ a.val + c.val = b.val + c.val
    rw [add_comm a.val c.val, add_comm b.val c.val]
    rcases hab with h | h
    · exact Or.inl (liftLt_add_left r m kind c.val h)
    · exact Or.inr (congrArg (c.val + ·) h)

private instance instWellFoundedLTLiftSyn (n r : ℕ) (m : MonomialOrder (Fin n))
    (kind : ModuleOrderKind) : WellFoundedLT (LiftSyn n r m kind) :=
  ⟨InvImage.wf LiftSyn.val (wf_liftLt r m kind)⟩

private noncomputable def liftMonomialOrder {n : ℕ} (r : ℕ) (m : MonomialOrder (Fin n))
    (kind : ModuleOrderKind) : MonomialOrder.{0, 0} (Fin (n + r)) where
  syn := LiftSyn n r m kind
  addCommMonoidSyn := instAddCommMonoidLiftSyn n r m kind
  linearOrderSyn := instLinearOrderLiftSyn n r m kind
  isOrderedAddMonoid_syn := instIsOrderedAddMonoidLiftSyn n r m kind
  toSyn :=
    { toFun := LiftSyn.mk
      invFun := LiftSyn.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  toSyn_monotone := fun a b hab => by
    change liftLt r m kind a b ∨ a = b
    by_cases heq : a = b
    · exact Or.inr heq
    · left
      have hdle : yDeg (splitY a) ≤ yDeg (splitY b) := yDeg_mono (splitY_mono hab)
      rcases lt_or_eq_of_le hdle with hlt | hdeq
      · exact Or.inl hlt
      · refine Or.inr ⟨hdeq, ?_⟩
        have hyle : splitY a ≤ splitY b := splitY_mono hab
        have hxle : splitX a ≤ splitX b := splitX_mono hab
        cases kind with
        | pot =>
          by_cases hyeq : splitY a = splitY b
          · right
            refine ⟨hyeq, lt_of_le_of_ne (m.toSyn_monotone hxle) ?_⟩
            intro heqx
            exact heq (split_ext (m.toSyn.injective heqx) hyeq)
          · exact Or.inl (yLexLt_of_le_ne hyle hyeq)
        | top =>
          by_cases hxeq : splitX a = splitX b
          · right
            refine ⟨hxeq, yLexLt_of_le_ne hyle ?_⟩
            intro hyeq
            exact heq (split_ext hxeq hyeq)
          · exact Or.inl (lt_of_le_of_ne (m.toSyn_monotone hxle)
              (fun h => hxeq (m.toSyn.injective h)))
  wellFoundedLT_syn := instWellFoundedLTLiftSyn n r m kind

/-! ### Section 3: Embedding vectors into `K[x_1, ..., x_n, y_1, ..., y_r]` and ideal transfer -/

private noncomputable def embedXMon {n r : ℕ} (α : Fin n →₀ ℕ) : Fin (n + r) →₀ ℕ :=
  α.mapDomain (Fin.castAdd r)

private noncomputable def combineMon {n r : ℕ} (α : Fin n →₀ ℕ) (j : Fin r) :
    Fin (n + r) →₀ ℕ :=
  embedXMon (r := r) α + Finsupp.single (Fin.natAdd n j) 1

private lemma splitX_embedXMon {n r : ℕ} (α : Fin n →₀ ℕ) :
    splitX (embedXMon (r := r) α) = α := by
  ext i
  simp [splitX_apply, embedXMon, Finsupp.mapDomain_apply (Fin.castAdd_injective n r)]

private lemma splitY_embedXMon {n r : ℕ} (α : Fin n →₀ ℕ) :
    splitY (embedXMon (r := r) α) = 0 := by
  ext j
  simp only [splitY_apply, embedXMon, Finsupp.coe_zero, Pi.zero_apply]
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨i, hi⟩
  have h1 : (Fin.castAdd r i).val < n := i.isLt
  have h2 : n ≤ (Fin.natAdd n j).val := Nat.le_add_right n j.val
  rw [hi] at h1
  omega

private lemma splitX_combineMon {n r : ℕ} (α : Fin n →₀ ℕ) (j : Fin r) :
    splitX (combineMon α j) = α := by
  rw [combineMon, splitX_add, splitX_embedXMon]
  ext i
  simp only [splitX_apply, Finsupp.add_apply]
  have hne : Fin.castAdd r i ≠ Fin.natAdd n j := by
    intro h
    have h1 : (Fin.castAdd r i).val < n := i.isLt
    have h2 : n ≤ (Fin.natAdd n j).val := Nat.le_add_right n j.val
    rw [h] at h1
    omega
  simp [Finsupp.single_eq_of_ne hne]

private lemma splitY_combineMon {n r : ℕ} (α : Fin n →₀ ℕ) (j : Fin r) :
    splitY (combineMon α j) = Finsupp.single j 1 := by
  rw [combineMon, splitY_add, splitY_embedXMon, zero_add]
  ext k
  simp only [splitY_apply]
  by_cases hkj : k = j
  · subst hkj; simp
  · have hne : Fin.natAdd n k ≠ Fin.natAdd n j := fun h => hkj (Fin.natAdd_injective _ _ h)
    simp [Finsupp.single_eq_of_ne hkj, Finsupp.single_eq_of_ne hne]

private lemma yDeg_combineMon {n r : ℕ} (α : Fin n →₀ ℕ) (j : Fin r) :
    yDeg (splitY (combineMon α j)) = 1 := by
  rw [splitY_combineMon]; simp [yDeg]

private lemma combineMon_eq_of_splitY {n r : ℕ} {γ : Fin (n + r) →₀ ℕ} {j : Fin r}
    (hy : splitY γ = Finsupp.single j 1) :
    combineMon (splitX γ) j = γ := by
  apply split_ext
  · exact splitX_combineMon _ _
  · rw [splitY_combineMon, hy]

private lemma embedXMon_eq_of_splitY {n r : ℕ} {γ : Fin (n + r) →₀ ℕ}
    (hy : splitY γ = 0) :
    embedXMon (r := r) (splitX γ) = γ := by
  apply split_ext
  · exact splitX_embedXMon _
  · rw [splitY_embedXMon, hy]

private lemma liftLt_combineMon_iff {n r : ℕ} (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
    (a b : (Fin n →₀ ℕ) × Fin r) :
    liftLt r m kind (combineMon a.1 a.2) (combineMon b.1 b.2) ↔ modMonomialLt m kind a b := by
  unfold liftLt
  rw [yDeg_combineMon, yDeg_combineMon]
  simp only [lt_self_iff_false, false_or, true_and,
    splitX_combineMon, splitY_combineMon, yLexLt_single_iff]
  cases kind with
  | pot =>
    simp only [modMonomialLt]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · have h2' : a.2 = b.2 := by
          by_contra hne
          have := congrArg (fun f : Fin r →₀ ℕ => f a.2) h1
          simp [Finsupp.single_eq_of_ne hne] at this
        exact Or.inr ⟨h2', h2⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨by rw [h1], h2⟩
  | top =>
    simp only [modMonomialLt]

private noncomputable def embedVec {K : Type*} [CommRing K] {n r : ℕ}
    (v : Fin r → MvPolynomial (Fin n) K) : MvPolynomial (Fin (n + r)) K :=
  ∑ j : Fin r, MvPolynomial.rename (Fin.castAdd r) (v j) * MvPolynomial.X (Fin.natAdd n j)

private lemma coeff_embedVec_combineMon {K : Type*} [CommRing K] {n r : ℕ}
    (v : Fin r → MvPolynomial (Fin n) K) (α : Fin n →₀ ℕ) (j : Fin r) :
    (embedVec v).coeff (combineMon α j) = (v j).coeff α := by
  simp only [embedVec, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single j]
  · rw [MvPolynomial.X, MvPolynomial.coeff_mul_monomial',
      if_pos (by rw [combineMon]; exact le_add_self)]
    have hsub : combineMon α j - Finsupp.single (Fin.natAdd n j) 1 =
        α.mapDomain (Fin.castAdd r) := by
      simp [combineMon, embedXMon]
    rw [hsub, MvPolynomial.coeff_rename_mapDomain _ (Fin.castAdd_injective n r), mul_one]
  · intro k _ hkj
    rw [MvPolynomial.X, MvPolynomial.coeff_mul_monomial']
    split_ifs with hle
    · exfalso
      have hk := hle (Fin.natAdd n k)
      have hval : combineMon α j (Fin.natAdd n k) = 0 := by
        have := congrArg (fun f : Fin r →₀ ℕ => f k) (splitY_combineMon α j)
        simpa [splitY_apply, Finsupp.single_eq_of_ne hkj] using this
      simp [hval] at hk
    · rfl
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma coeff_embedVec_of_yDeg_ne_one {K : Type*} [CommRing K] {n r : ℕ}
    (v : Fin r → MvPolynomial (Fin n) K) {γ : Fin (n + r) →₀ ℕ}
    (hγ : yDeg (splitY γ) ≠ 1) :
    (embedVec v).coeff γ = 0 := by
  simp only [embedVec, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [MvPolynomial.X, MvPolynomial.coeff_mul_monomial']
  split_ifs with hle
  · have hzero : (MvPolynomial.rename (Fin.castAdd r) (v j)).coeff
        (γ - Finsupp.single (Fin.natAdd n j) 1) = 0 := by
      rw [MvPolynomial.coeff_rename_eq_zero]
      intro α hα
      exfalso
      apply hγ
      have hγeq : γ = combineMon α j := by
        rw [combineMon, embedXMon, hα]
        exact (tsub_add_cancel_of_le hle).symm
      rw [hγeq]
      exact yDeg_combineMon α j
    rw [hzero, zero_mul]
  · rfl

private lemma embedVec_isHomogeneous {K : Type*} [CommRing K] {n r : ℕ}
    {v : Fin r → MvPolynomial (Fin n) K} {k : ℕ} (hv : IsHomogeneousVec v k) :
    (embedVec v).IsHomogeneous (k + 1) := by
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  have h1 : (MvPolynomial.rename (Fin.castAdd r) (v j)).IsHomogeneous k := by
    intro γ hγ
    by_contra hne
    apply hγ
    rw [MvPolynomial.coeff_rename_eq_zero]
    intro α hα
    by_contra hvn
    apply hne
    have hsum : Finsupp.weight (1 : Fin n → ℕ) α = k := hv j hvn
    rw [← hα, Finsupp.weight_apply]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    simpa [Finsupp.weight_apply] using hsum
  have h2 : (MvPolynomial.X (Fin.natAdd n j) : MvPolynomial (Fin (n + r)) K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K (Fin.natAdd n j)
  exact h1.mul h2

private noncomputable def projVec {K : Type*} [CommRing K] {n r : ℕ}
    (F : MvPolynomial (Fin (n + r)) K) : Fin r → MvPolynomial (Fin n) K :=
  fun j =>
    letI := Classical.decEq (Fin r →₀ ℕ)
    ∑ γ ∈ F.support,
      if splitY γ = Finsupp.single j 1 then MvPolynomial.monomial (splitX γ) (F.coeff γ) else 0

private noncomputable def constY {K : Type*} [CommRing K] {n r : ℕ}
    (F : MvPolynomial (Fin (n + r)) K) : MvPolynomial (Fin n) K :=
  letI := Classical.decEq (Fin r →₀ ℕ)
  ∑ γ ∈ F.support,
    if splitY γ = 0 then MvPolynomial.monomial (splitX γ) (F.coeff γ) else 0

private lemma coeff_projVec {K : Type*} [CommRing K] {n r : ℕ}
    (F : MvPolynomial (Fin (n + r)) K) (j : Fin r) (α : Fin n →₀ ℕ) :
    (projVec F j).coeff α = F.coeff (combineMon α j) := by
  classical
  simp only [projVec, MvPolynomial.coeff_sum]
  by_cases hmem : combineMon α j ∈ F.support
  · rw [Finset.sum_eq_single (combineMon α j)]
    · simp [splitY_combineMon, splitX_combineMon]
    · intro γ _ hne
      split_ifs with hy
      · rw [MvPolynomial.coeff_monomial, if_neg]
        intro hxe
        apply hne
        rw [← hxe]
        exact (combineMon_eq_of_splitY hy).symm
      · simp
    · intro h; exact absurd hmem h
  · have hF0 : F.coeff (combineMon α j) = 0 := by
      by_contra hne
      exact hmem (MvPolynomial.mem_support_iff.mpr hne)
    rw [hF0]
    refine Finset.sum_eq_zero fun γ hγ => ?_
    split_ifs with hy
    · rw [MvPolynomial.coeff_monomial, if_neg]
      intro hxe
      apply hmem
      have hγeq : combineMon α j = γ := by
        rw [← hxe]; exact combineMon_eq_of_splitY hy
      rw [hγeq]
      exact hγ
    · simp

private lemma coeff_constY {K : Type*} [CommRing K] {n r : ℕ}
    (F : MvPolynomial (Fin (n + r)) K) (α : Fin n →₀ ℕ) :
    (constY F).coeff α = F.coeff (embedXMon (r := r) α) := by
  classical
  simp only [constY, MvPolynomial.coeff_sum]
  by_cases hmem : embedXMon (r := r) α ∈ F.support
  · rw [Finset.sum_eq_single (embedXMon (r := r) α)]
    · simp [splitY_embedXMon, splitX_embedXMon]
    · intro γ _ hne
      split_ifs with hy
      · rw [MvPolynomial.coeff_monomial, if_neg]
        intro hxe
        apply hne
        rw [← hxe]
        exact (embedXMon_eq_of_splitY hy).symm
      · simp
    · intro h; exact absurd hmem h
  · have hF0 : F.coeff (embedXMon (r := r) α) = 0 := by
      by_contra hne
      exact hmem (MvPolynomial.mem_support_iff.mpr hne)
    rw [hF0]
    refine Finset.sum_eq_zero fun γ hγ => ?_
    split_ifs with hy
    · rw [MvPolynomial.coeff_monomial, if_neg]
      intro hxe
      apply hmem
      have hγeq : embedXMon (r := r) α = γ := by
        rw [← hxe]; exact embedXMon_eq_of_splitY hy
      rw [hγeq]
      exact hγ
    · simp

private lemma projVec_embedVec {K : Type*} [CommRing K] {n r : ℕ}
    (v : Fin r → MvPolynomial (Fin n) K) : projVec (embedVec v) = v := by
  funext j; ext α
  rw [coeff_projVec, coeff_embedVec_combineMon]

private lemma constY_embedVec {K : Type*} [CommRing K] {n r : ℕ}
    (v : Fin r → MvPolynomial (Fin n) K) : constY (embedVec v) = 0 := by
  ext α
  rw [coeff_constY, MvPolynomial.coeff_zero]
  apply coeff_embedVec_of_yDeg_ne_one
  rw [splitY_embedXMon]
  simp [yDeg]

private lemma projVec_zero {K : Type*} [CommRing K] {n r : ℕ} :
    projVec (0 : MvPolynomial (Fin (n + r)) K) = 0 := by
  funext j; ext α; simp [coeff_projVec]

private lemma constY_zero {K : Type*} [CommRing K] {n r : ℕ} :
    constY (0 : MvPolynomial (Fin (n + r)) K) = 0 := by
  ext α; simp [coeff_constY]

private lemma projVec_add {K : Type*} [CommRing K] {n r : ℕ}
    (F G : MvPolynomial (Fin (n + r)) K) :
    projVec (F + G) = projVec F + projVec G := by
  funext j; ext α; simp [coeff_projVec, MvPolynomial.coeff_add]

private lemma constY_add {K : Type*} [CommRing K] {n r : ℕ}
    (F G : MvPolynomial (Fin (n + r)) K) :
    constY (F + G) = constY F + constY G := by
  ext α; simp [coeff_constY, MvPolynomial.coeff_add]

private lemma constY_eq_zero_iff {K : Type*} [CommRing K] {n r : ℕ}
    (F : MvPolynomial (Fin (n + r)) K) :
    constY F = 0 ↔ ∀ γ ∈ F.support, 1 ≤ yDeg (splitY γ) := by
  constructor
  · intro h γ hγ
    by_contra hlt
    have h0 : yDeg (splitY γ) = 0 := by omega
    have hsy : splitY γ = 0 := (yDeg_eq_zero_iff _).mp h0
    have hF0 : F.coeff γ = 0 := by
      rw [← embedXMon_eq_of_splitY hsy, ← coeff_constY, h, MvPolynomial.coeff_zero]
    exact MvPolynomial.mem_support_iff.mp hγ hF0
  · intro h
    ext α
    rw [coeff_constY, MvPolynomial.coeff_zero]
    by_contra hne
    have h1 := h (embedXMon (r := r) α) (MvPolynomial.mem_support_iff.mpr hne)
    rw [splitY_embedXMon] at h1
    simp [yDeg] at h1

private lemma constY_mul_of_constY_eq_zero {K : Type*} [CommRing K] {n r : ℕ}
    (q F : MvPolynomial (Fin (n + r)) K) (hF : constY F = 0) :
    constY (q * F) = 0 := by
  rw [constY_eq_zero_iff] at hF ⊢
  intro γ hγ
  have hne : (q * F).coeff γ ≠ 0 := MvPolynomial.mem_support_iff.mp hγ
  rw [MvPolynomial.coeff_mul] at hne
  obtain ⟨x, hx, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hxsum : x.1 + x.2 = γ := Finset.mem_antidiagonal.mp hx
  have hFx2 : F.coeff x.2 ≠ 0 := right_ne_zero_of_mul hterm
  have h1 := hF x.2 (MvPolynomial.mem_support_iff.mpr hFx2)
  rw [← hxsum, splitY_add, yDeg_add]
  omega

private lemma projVec_mul_of_constY_eq_zero {K : Type*} [CommRing K] {n r : ℕ}
    (q F : MvPolynomial (Fin (n + r)) K) (hF : constY F = 0) :
    projVec (q * F) = constY q • projVec F := by
  have hF' := (constY_eq_zero_iff F).mp hF
  funext j; ext α
  rw [coeff_projVec, Pi.smul_apply, smul_eq_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  let S1 := (Finset.antidiagonal (combineMon α j)).filter (fun p => splitY p.1 = 0)
  have hsum_eq :
      (∑ p ∈ Finset.antidiagonal (combineMon α j), q.coeff p.1 * F.coeff p.2) =
      ∑ p ∈ S1, q.coeff p.1 * F.coeff p.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    split_ifs with hpy
    · rfl
    · by_cases hFp2 : F.coeff p.2 = 0
      · simp [hFp2]
      · exfalso
        have h1 := hF' p.2 (MvPolynomial.mem_support_iff.mpr hFp2)
        have hsum : p.1 + p.2 = combineMon α j := Finset.mem_antidiagonal.mp hp
        have hdeg : yDeg (splitY p.1) + yDeg (splitY p.2) = 1 := by
          rw [← yDeg_add, ← splitY_add, hsum, yDeg_combineMon]
        have h0 : yDeg (splitY p.1) = 0 := by omega
        exact hpy ((yDeg_eq_zero_iff _).mp h0)
  rw [hsum_eq]
  symm
  refine Finset.sum_nbij'
    (fun p => (embedXMon (r := r) p.1, combineMon p.2 j))
    (fun p => (splitX p.1, splitX p.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_antidiagonal] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, splitY_embedXMon p.1⟩
    apply split_ext
    · rw [splitX_add, splitX_embedXMon, splitX_combineMon, splitX_combineMon, hp]
    · rw [splitY_add, splitY_embedXMon, zero_add, splitY_combineMon, splitY_combineMon]
  · intro p hp
    have hmem := (Finset.mem_filter.mp hp).1
    rw [Finset.mem_antidiagonal] at hmem ⊢
    rw [← splitX_add, hmem, splitX_combineMon]
  · intro p _
    exact Prod.ext (splitX_embedXMon p.1) (splitX_combineMon p.2 j)
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, hpy1⟩
    have hsum : p.1 + p.2 = combineMon α j := Finset.mem_antidiagonal.mp hmem
    have hpy2 : splitY p.2 = Finsupp.single j 1 := by
      have := congrArg splitY hsum
      rw [splitY_add, hpy1, zero_add, splitY_combineMon] at this
      exact this
    exact Prod.ext (embedXMon_eq_of_splitY hpy1) (combineMon_eq_of_splitY hpy2)
  · intro p _
    rw [coeff_constY, coeff_projVec]

private lemma embedVec_projVec_of_yDeg_eq_one {K : Type*} [CommRing K] {n r : ℕ}
    {F : MvPolynomial (Fin (n + r)) K} (hF : ∀ γ ∈ F.support, yDeg (splitY γ) = 1) :
    embedVec (projVec F) = F := by
  ext γ
  by_cases h1 : yDeg (splitY γ) = 1
  · obtain ⟨j, hj⟩ := (yDeg_eq_one_iff _).mp h1
    have hγ := combineMon_eq_of_splitY hj
    rw [← hγ, coeff_embedVec_combineMon, coeff_projVec]
  · rw [coeff_embedVec_of_yDeg_ne_one _ h1]
    symm
    by_contra hne
    exact h1 (hF γ (MvPolynomial.mem_support_iff.mpr hne))

private lemma weight_combineMon {n r : ℕ} (α : Fin n →₀ ℕ) (j : Fin r) :
    Finsupp.weight (1 : Fin (n + r) → ℕ) (combineMon α j) =
      Finsupp.weight (1 : Fin n → ℕ) α + 1 := by
  rw [combineMon, map_add, embedXMon]
  have h1 : Finsupp.weight (1 : Fin (n + r) → ℕ) (α.mapDomain (Fin.castAdd r)) =
      Finsupp.weight (1 : Fin n → ℕ) α := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
  have h2 : Finsupp.weight (1 : Fin (n + r) → ℕ) (Finsupp.single (Fin.natAdd n j) 1) = 1 := by
    simp [Finsupp.weight_apply]
  rw [h1, h2]

private lemma projVec_isHomogeneous {K : Type*} [CommRing K] {n r : ℕ}
    {F : MvPolynomial (Fin (n + r)) K} {k : ℕ}
    (hFhom : F.IsHomogeneous k) (hFne : F ≠ 0)
    (hF1 : ∀ γ ∈ F.support, yDeg (splitY γ) = 1) :
    1 ≤ k ∧ IsHomogeneousVec (projVec F) (k - 1) ∧ vecTotalDegree (projVec F) ≤ k - 1 := by
  have h1le : 1 ≤ k := by
    obtain ⟨γ, hγ⟩ := MvPolynomial.support_nonempty.mpr hFne
    have hγ1 := hF1 γ hγ
    obtain ⟨j, hj⟩ := (yDeg_eq_one_iff _).mp hγ1
    have hγeq := combineMon_eq_of_splitY hj
    have hsumk : Finsupp.weight (1 : Fin (n + r) → ℕ) γ = k :=
      hFhom (MvPolynomial.mem_support_iff.mp hγ)
    rw [← hγeq, weight_combineMon] at hsumk
    omega
  have hhom : IsHomogeneousVec (projVec F) (k - 1) := by
    intro j α hα
    rw [coeff_projVec] at hα
    have hsumk : Finsupp.weight (1 : Fin (n + r) → ℕ) (combineMon α j) = k := hFhom hα
    rw [weight_combineMon] at hsumk
    omega
  have hdeg : vecTotalDegree (projVec F) ≤ k - 1 := by
    rw [vecTotalDegree, Finset.sup_le_iff]
    intro j _
    exact (hhom j).totalDegree_le
  exact ⟨h1le, hhom, hdeg⟩

private lemma degree_embedVec_iff {K : Type*} [CommRing K] {n r : ℕ}
    (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
    {v : Fin r → MvPolynomial (Fin n) K} (hv : v ≠ 0) (t : (Fin n →₀ ℕ) × Fin r) :
    (liftMonomialOrder r m kind).degree (embedVec v) = combineMon t.1 t.2 ↔
      IsModLeadingMonomial m kind v t := by
  let M := liftMonomialOrder r m kind
  have hEvNe : embedVec v ≠ 0 := by
    intro h
    apply hv
    rw [← projVec_embedVec v, h, projVec_zero]
  constructor
  · intro hdeg
    refine ⟨?_, ?_⟩
    · rw [mem_vecSupport_iff, ← coeff_embedVec_combineMon, ← hdeg]
      exact (M.coeff_degree_ne_zero_iff).mpr hEvNe
    · intro s hs
      have hne : (embedVec v).coeff (combineMon s.1 s.2) ≠ 0 := by
        rw [coeff_embedVec_combineMon]
        exact (mem_vecSupport_iff v s).mp hs
      have hle : M.toSyn (combineMon s.1 s.2) ≤ M.toSyn (M.degree (embedVec v)) :=
        M.le_degree (MvPolynomial.mem_support_iff.mpr hne)
      rw [hdeg] at hle
      rcases hle with hlt | heq
      · exact Or.inl ((liftLt_combineMon_iff m kind s t).mp hlt)
      · right
        change combineMon s.1 s.2 = combineMon t.1 t.2 at heq
        have hx : s.1 = t.1 := by
          have := congrArg splitX heq
          simpa [splitX_combineMon] using this
        have hy : s.2 = t.2 := by
          have := congrArg splitY heq
          rw [splitY_combineMon, splitY_combineMon] at this
          by_contra hne'
          have := congrArg (fun f : Fin r →₀ ℕ => f s.2) this
          simp [Finsupp.single_eq_of_ne hne'] at this
        exact Prod.ext hx hy
  · intro ht
    have hcoeff : (embedVec v).coeff (combineMon t.1 t.2) ≠ 0 := by
      rw [coeff_embedVec_combineMon]
      exact (mem_vecSupport_iff v t).mp ht.1
    have hle1 : M.toSyn (combineMon t.1 t.2) ≤ M.toSyn (M.degree (embedVec v)) :=
      M.le_degree (MvPolynomial.mem_support_iff.mpr hcoeff)
    have hdeg_coeff : (embedVec v).coeff (M.degree (embedVec v)) ≠ 0 :=
      (M.coeff_degree_ne_zero_iff).mpr hEvNe
    have hdeg_y1 : yDeg (splitY (M.degree (embedVec v))) = 1 := by
      by_contra hne1
      exact hdeg_coeff (coeff_embedVec_of_yDeg_ne_one v hne1)
    obtain ⟨j, hj⟩ := (yDeg_eq_one_iff _).mp hdeg_y1
    let s : (Fin n →₀ ℕ) × Fin r := (splitX (M.degree (embedVec v)), j)
    have hseq : combineMon s.1 s.2 = M.degree (embedVec v) := combineMon_eq_of_splitY hj
    have hsmem : s ∈ vecSupport v := by
      rw [mem_vecSupport_iff, ← coeff_embedVec_combineMon, hseq]
      exact hdeg_coeff
    have hle2 : M.toSyn (M.degree (embedVec v)) ≤ M.toSyn (combineMon t.1 t.2) := by
      rw [← hseq]
      rcases ht.2 s hsmem with hlt | heq
      · exact Or.inl ((liftLt_combineMon_iff m kind s t).mpr hlt)
      · rw [heq]
    exact M.toSyn.injective (le_antisymm hle2 hle1)

private lemma ideal_to_module_transfer (K : Type) [Field K] (B : ℕ → ℕ → ℕ)
    (hB : HasIdealGroebnerDegreeBound K B)
    (n r d : ℕ) (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
    (S : Finset (Fin r → MvPolynomial (Fin n) K))
    (hS : ∀ v ∈ S, ∃ k ≤ d, IsHomogeneousVec v k) :
    ∃ G : Finset (Fin r → MvPolynomial (Fin n) K),
      IsHomogeneousModuleGroebnerBasis m kind
        (Submodule.span (MvPolynomial (Fin n) K) (↑S : Set _))
        G (B (n + r) (max (d + 1) 2) - 1) := by
  classical
  let R := MvPolynomial (Fin n) K
  let P := MvPolynomial (Fin (n + r)) K
  let M : Submodule R (Fin r → R) := Submodule.span R (↑S : Set _)
  let Q : Finset P :=
    (Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin r)).image
      (fun p => MvPolynomial.X (Fin.natAdd n p.1) * MvPolynomial.X (Fin.natAdd n p.2))
  let S_id : Finset P := S.image embedVec ∪ Q
  let I : Ideal P := Ideal.span (↑S_id : Set P)
  have hS_id_hom : ∀ f ∈ S_id, ∃ k ≤ max (d + 1) 2, f.IsHomogeneous k := by
    intro f hf
    rcases Finset.mem_union.mp hf with hf1 | hf2
    · obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hf1
      obtain ⟨k, hkd, hvhom⟩ := hS v hvS
      exact ⟨k + 1, le_trans (Nat.add_le_add_right hkd 1) (le_max_left _ _),
        embedVec_isHomogeneous hvhom⟩
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hf2
      refine ⟨2, le_max_right _ _, ?_⟩
      exact (MvPolynomial.isHomogeneous_X K _).mul (MvPolynomial.isHomogeneous_X K _)
  let M_ord := liftMonomialOrder r m kind
  obtain ⟨G_id, hG_id_sub, _, hG_id_hom, hG_id_div⟩ :=
    hB (n + r) (max (d + 1) 2) M_ord S_id hS_id_hom
  have hI_prop : ∀ F ∈ I, constY F = 0 ∧ projVec F ∈ M := by
    intro F hF
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
    · intro f hf
      have hf' : f ∈ S_id := hf
      rcases Finset.mem_union.mp hf' with hf1 | hf2
      · obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hf1
        exact ⟨constY_embedVec v, by rw [projVec_embedVec]; exact Submodule.subset_span hvS⟩
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hf2
        have hy2 : ∀ γ, (MvPolynomial.X (Fin.natAdd n p.1) *
            MvPolynomial.X (Fin.natAdd n p.2) : P).coeff γ ≠ 0 →
            yDeg (splitY γ) = 2 := by
          intro γ hγ
          have hmon : (MvPolynomial.X (Fin.natAdd n p.1) *
              MvPolynomial.X (Fin.natAdd n p.2) : P) =
              MvPolynomial.monomial (Finsupp.single (Fin.natAdd n p.1) 1 +
                Finsupp.single (Fin.natAdd n p.2) 1) 1 := by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
          rw [hmon, MvPolynomial.coeff_monomial] at hγ
          split_ifs at hγ with hEq
          · rw [← hEq, splitY_add, yDeg_add]
            have h1 : yDeg (splitY (Finsupp.single (Fin.natAdd n p.1) 1 : Fin (n + r) →₀ ℕ)) = 1 := by
              have : splitY (Finsupp.single (Fin.natAdd n p.1) 1 : Fin (n + r) →₀ ℕ) =
                  Finsupp.single p.1 1 := by
                ext k; simp only [splitY_apply]
                by_cases hkp : k = p.1
                · subst hkp; simp
                · simp [Finsupp.single_eq_of_ne hkp,
                    Finsupp.single_eq_of_ne (fun h => hkp (Fin.natAdd_injective _ _ h))]
              rw [this]; simp [yDeg]
            have h2 : yDeg (splitY (Finsupp.single (Fin.natAdd n p.2) 1 : Fin (n + r) →₀ ℕ)) = 1 := by
              have : splitY (Finsupp.single (Fin.natAdd n p.2) 1 : Fin (n + r) →₀ ℕ) =
                  Finsupp.single p.2 1 := by
                ext k; simp only [splitY_apply]
                by_cases hkp : k = p.2
                · subst hkp; simp
                · simp [Finsupp.single_eq_of_ne hkp,
                    Finsupp.single_eq_of_ne (fun h => hkp (Fin.natAdd_injective _ _ h))]
              rw [this]; simp [yDeg]
            omega
          · exact absurd rfl hγ
        constructor
        · rw [constY_eq_zero_iff]
          intro γ hγ
          have := hy2 γ (MvPolynomial.mem_support_iff.mp hγ)
          omega
        · have hzero : projVec (MvPolynomial.X (Fin.natAdd n p.1) *
              MvPolynomial.X (Fin.natAdd n p.2) : P) = 0 := by
            funext j; ext α
            rw [coeff_projVec, Pi.zero_apply, MvPolynomial.coeff_zero]
            by_contra hne
            have := hy2 _ hne
            rw [yDeg_combineMon] at this
            omega
          rw [hzero]
          exact Submodule.zero_mem M
    · exact ⟨constY_zero, by rw [projVec_zero]; exact Submodule.zero_mem M⟩
    · intro x y _ _ hx hy
      exact ⟨by rw [constY_add, hx.1, hy.1, add_zero],
        by rw [projVec_add]; exact Submodule.add_mem M hx.2 hy.2⟩
    · intro q x _ hx
      exact ⟨constY_mul_of_constY_eq_zero q x hx.1,
        by rw [smul_eq_mul, projVec_mul_of_constY_eq_zero q x hx.1]
           exact Submodule.smul_mem M (constY q) hx.2⟩
  have hM_embed : ∀ v ∈ M, embedVec v ∈ I := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · intro w hwS
      exact Ideal.subset_span (Finset.mem_union_left Q (Finset.mem_image_of_mem embedVec hwS))
    · simp only [embedVec, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]
      exact I.zero_mem
    · intro x y _ _ hx hy
      have hadd : embedVec (x + y) = embedVec x + embedVec y := by
        simp only [embedVec, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      rw [hadd]
      exact I.add_mem hx hy
    · intro q x _ hx
      have hsmul : embedVec (q • x) = MvPolynomial.rename (Fin.castAdd r) q * embedVec x := by
        simp only [embedVec, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
      rw [hsmul]
      exact I.mul_mem_left _ hx
  let G_filt : Finset P :=
    G_id.filter (fun g => g ≠ 0 ∧ yDeg (splitY (M_ord.degree g)) = 1)
  let G : Finset (Fin r → R) := G_filt.image projVec
  have hG_filt_pure : ∀ g ∈ G_filt, ∀ γ ∈ g.support, yDeg (splitY γ) = 1 := by
    intro g hg γ hγ
    rcases Finset.mem_filter.mp hg with ⟨hgG, _, hdeg1⟩
    have h1le : 1 ≤ yDeg (splitY γ) :=
      (constY_eq_zero_iff g).mp (hI_prop g (hG_id_sub hgG)).1 γ hγ
    have hle_deg : M_ord.toSyn γ ≤ M_ord.toSyn (M_ord.degree g) :=
      M_ord.le_degree hγ
    have hle1 : yDeg (splitY γ) ≤ 1 := by
      rw [← hdeg1]
      rcases hle_deg with hlt | heq
      · rcases hlt with hd | ⟨hd, _⟩
        · exact le_of_lt hd
        · exact le_of_eq hd
      · change γ = M_ord.degree g at heq
        rw [heq]
    omega
  have hGsub : (↑G : Set (Fin r → R)) ⊆ (M : Set _) := by
    intro v hv
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv
    exact (hI_prop g (hG_id_sub (Finset.mem_filter.mp hg).1)).2
  have hGdiv : ∀ v ∈ M, ∀ tv, IsModLeadingMonomial m kind v tv →
      ∃ g ∈ G, ∃ tg, IsModLeadingMonomial m kind g tg ∧ modMonomialDvd tg tv := by
    intro v hvM tv htv
    have hvne : v ≠ 0 := by
      intro h0
      have := htv.1
      rw [h0, (vecSupport_eq_empty_iff 0).mpr rfl] at this
      exact Finset.notMem_empty _ this
    have hEvI : embedVec v ∈ I := hM_embed v hvM
    have hEvNe : embedVec v ≠ 0 := by
      intro h0
      apply hvne
      rw [← projVec_embedVec v, h0, projVec_zero]
    obtain ⟨g, hgG_id, hgne, hgle⟩ := hG_id_div (embedVec v) hEvI hEvNe
    have hEv_deg : M_ord.degree (embedVec v) = combineMon tv.1 tv.2 :=
      (degree_embedVec_iff m kind hvne tv).mpr htv
    have hg_deg_ge1 : 1 ≤ yDeg (splitY (M_ord.degree g)) := by
      have hsupp : M_ord.degree g ∈ g.support :=
        MvPolynomial.mem_support_iff.mpr ((M_ord.coeff_degree_ne_zero_iff).mpr hgne)
      exact (constY_eq_zero_iff g).mp (hI_prop g (hG_id_sub hgG_id)).1 _ hsupp
    have hg_deg_le1 : yDeg (splitY (M_ord.degree g)) ≤ 1 := by
      have := yDeg_mono (splitY_mono hgle)
      rw [hEv_deg, yDeg_combineMon] at this
      exact this
    have hg_deg_eq1 : yDeg (splitY (M_ord.degree g)) = 1 := by omega
    have hg_filt : g ∈ G_filt := Finset.mem_filter.mpr ⟨hgG_id, hgne, hg_deg_eq1⟩
    have hpure : embedVec (projVec g) = g :=
      embedVec_projVec_of_yDeg_eq_one (hG_filt_pure g hg_filt)
    have hpg_ne : projVec g ≠ 0 := by
      intro h0
      apply hgne
      rw [← hpure, h0]
      simp [embedVec]
    obtain ⟨jg, hjg⟩ := (yDeg_eq_one_iff _).mp hg_deg_eq1
    let tg : (Fin n →₀ ℕ) × Fin r := (splitX (M_ord.degree g), jg)
    have htg_eq : combineMon tg.1 tg.2 = M_ord.degree g := combineMon_eq_of_splitY hjg
    have htg_lm : IsModLeadingMonomial m kind (projVec g) tg := by
      rw [← degree_embedVec_iff m kind hpg_ne tg, hpure, htg_eq]
    have hdvd : modMonomialDvd tg tv := by
      rw [← htg_eq, hEv_deg] at hgle
      refine ⟨?_, ?_⟩
      · have hyle := splitY_mono hgle
        rw [splitY_combineMon, splitY_combineMon] at hyle
        have h1 := hyle tg.2
        simp only [Finsupp.single_eq_same] at h1
        by_contra hne
        rw [Finsupp.single_eq_of_ne hne] at h1
        omega
      · have hxle := splitX_mono hgle
        simpa [splitX_combineMon] using hxle
    exact ⟨projVec g, Finset.mem_image_of_mem projVec hg_filt, tg, htg_lm, hdvd⟩
  refine ⟨G, hGsub, span_eq_of_leading_div m kind M G hGsub hGdiv, ?_, hGdiv⟩
  intro v hv
  obtain ⟨g, hg_filt, rfl⟩ := Finset.mem_image.mp hv
  rcases Finset.mem_filter.mp hg_filt with ⟨hgG_id, hgne, _⟩
  obtain ⟨k, hkB, hghom⟩ := hG_id_hom g hgG_id
  obtain ⟨_, hphom, hpdeg⟩ := projVec_isHomogeneous hghom hgne (hG_filt_pure g hg_filt)
  exact ⟨⟨k - 1, Nat.sub_le_sub_right hkB 1, hphom⟩, le_trans hpdeg (Nat.sub_le_sub_right hkB 1)⟩

/-! ### Section 4: Unconditional sharp bound for `n = 1` -/

private lemma fin1_eq_single (α : Fin 1 →₀ ℕ) : α = Finsupp.single 0 (α 0) :=
  Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; simp

private noncomputable def shiftVec {K : Type*} [CommRing K] {r : ℕ} (k d : ℕ)
    (v : Fin r → MvPolynomial (Fin 1) K) : Fin r → MvPolynomial (Fin 1) K :=
  fun i => MvPolynomial.monomial (Finsupp.single 0 d) ((v i).coeff (Finsupp.single 0 k))

private lemma shiftVec_isHomogeneous {K : Type*} [CommRing K] {r : ℕ} (k d : ℕ)
    (v : Fin r → MvPolynomial (Fin 1) K) :
    IsHomogeneousVec (shiftVec k d v) d := by
  intro i
  apply MvPolynomial.isHomogeneous_monomial
  simp

private lemma coeff_shiftVec {K : Type*} [CommRing K] {r : ℕ} (k d : ℕ)
    (v : Fin r → MvPolynomial (Fin 1) K) (i : Fin r) (α : Fin 1 →₀ ℕ) :
    (shiftVec k d v i).coeff α =
      if α = Finsupp.single 0 d then (v i).coeff (Finsupp.single 0 k) else 0 := by
  simp only [shiftVec, MvPolynomial.coeff_monomial]
  by_cases h : α = Finsupp.single 0 d
  · simp [h]
  · simp [h, Ne.symm h]

private lemma shiftVec_add {K : Type*} [CommRing K] {r : ℕ} (k d : ℕ)
    (v w : Fin r → MvPolynomial (Fin 1) K) :
    shiftVec k d (v + w) = shiftVec k d v + shiftVec k d w := by
  funext i; ext α
  simp only [shiftVec, Pi.add_apply, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

private lemma shiftVec_zero {K : Type*} [CommRing K] {r : ℕ} (k d : ℕ) :
    shiftVec k d (0 : Fin r → MvPolynomial (Fin 1) K) = 0 := by
  funext i; simp [shiftVec]

private lemma shiftVec_mem_of_span {K : Type*} [CommRing K] {r d : ℕ}
    (S : Finset (Fin r → MvPolynomial (Fin 1) K))
    (hS : ∀ v ∈ S, ∃ l ≤ d, IsHomogeneousVec v l)
    {v : Fin r → MvPolynomial (Fin 1) K}
    (hv : v ∈ Submodule.span (MvPolynomial (Fin 1) K) (↑S : Set _))
    (k : ℕ) :
    shiftVec k (min k d) v ∈ Submodule.span (MvPolynomial (Fin 1) K) (↑S : Set _) := by
  classical
  let M := Submodule.span (MvPolynomial (Fin 1) K) (↑S : Set (Fin r → MvPolynomial (Fin 1) K))
  have hgen : ∀ w ∈ S, ∀ (q : MvPolynomial (Fin 1) K), shiftVec k (min k d) (q • w) ∈ M := by
    intro w hwS q
    obtain ⟨l, hld, hwhom⟩ := hS w hwS
    by_cases hlk : l ≤ k
    · have hlmin : l ≤ min k d := le_min hlk hld
      let c : K := q.coeff (Finsupp.single 0 (k - l))
      let p : MvPolynomial (Fin 1) K := MvPolynomial.monomial (Finsupp.single 0 (min k d - l)) c
      have heq : shiftVec k (min k d) (q • w) = p • w := by
        funext i
        have hwi : w i = MvPolynomial.monomial (Finsupp.single 0 l) ((w i).coeff (Finsupp.single 0 l)) := by
          ext α
          rw [MvPolynomial.coeff_monomial]
          by_cases hα : α = Finsupp.single 0 l
          · subst hα; simp
          · rw [if_neg (Ne.symm hα)]
            by_contra hne
            have hsum := hwhom i hne
            have hαl : α 0 = l := by
              rw [Finsupp.weight_apply, fin1_eq_single α] at hsum
              simpa using hsum
            exact hα (by rw [fin1_eq_single α, hαl])
        have hqw : ((q • w) i).coeff (Finsupp.single 0 k) = c * (w i).coeff (Finsupp.single 0 l) := by
          rw [Pi.smul_apply, smul_eq_mul]
          conv_lhs => rw [hwi]
          rw [MvPolynomial.coeff_mul_monomial', if_pos]
          · have hsub : Finsupp.single (0 : Fin 1) k - Finsupp.single 0 l =
                Finsupp.single 0 (k - l) := by
              refine Finsupp.ext fun j => ?_
              rw [Subsingleton.elim j 0]; simp
            rw [hsub]
          · intro j; rw [Subsingleton.elim j 0]; simp [hlk]
        ext α
        rw [coeff_shiftVec, hqw, Pi.smul_apply, smul_eq_mul]
        conv_rhs => rw [hwi]
        simp only [p, MvPolynomial.monomial_mul, ← Finsupp.single_add,
          Nat.sub_add_cancel hlmin, MvPolynomial.coeff_monomial]
        by_cases hα : α = Finsupp.single 0 (min k d)
        · simp [hα]
        · simp [hα, Ne.symm hα]
      rw [heq]
      exact Submodule.smul_mem M p (Submodule.subset_span hwS)
    · have hzero : shiftVec k (min k d) (q • w) = 0 := by
        funext i; ext α
        rw [coeff_shiftVec, Pi.zero_apply, MvPolynomial.coeff_zero]
        split_ifs
        · rw [Pi.smul_apply, smul_eq_mul, MvPolynomial.coeff_mul]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hsum : x.1 + x.2 = Finsupp.single 0 k := Finset.mem_antidiagonal.mp hx
          by_cases hwx : (w i).coeff x.2 = 0
          · simp [hwx]
          · exfalso
            have hlx : x.2 0 = l := by
              have hsum := hwhom i hwx
              rw [Finsupp.weight_apply, fin1_eq_single x.2] at hsum
              simpa using hsum
            have h0 := congrArg (fun f : Fin 1 →₀ ℕ => f 0) hsum
            simp only [Finsupp.add_apply, Finsupp.single_eq_same, hlx] at h0
            omega
        · rfl
      rw [hzero]
      exact Submodule.zero_mem M
  have hsum : ∀ (v : Fin r → MvPolynomial (Fin 1) K), v ∈ M →
      shiftVec k (min k d) v ∈ M := by
    intro v hvM
    have hvmem := (Finsupp.mem_span_iff_linearCombination (MvPolynomial (Fin 1) K)
      (↑S : Set (Fin r → MvPolynomial (Fin 1) K)) v).mp hvM
    obtain ⟨c, hc⟩ := hvmem
    rw [← hc, Finsupp.linearCombination_apply, Finsupp.sum]
    clear hc hvM
    induction c.support using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, shiftVec_zero]
      exact Submodule.zero_mem M
    | @insert x s hxs ih =>
      rw [Finset.sum_insert hxs, shiftVec_add]
      exact Submodule.add_mem M (hgen x.1 x.2 (c x)) ih
  exact hsum v hv

private lemma univariate_sharp_bound (K : Type) [Field K] (r d : ℕ)
    (m : MonomialOrder (Fin 1)) (kind : ModuleOrderKind)
    (S : Finset (Fin r → MvPolynomial (Fin 1) K))
    (hS : ∀ v ∈ S, ∃ l ≤ d, IsHomogeneousVec v l) :
    ∃ G : Finset (Fin r → MvPolynomial (Fin 1) K),
      G.card ≤ r ∧
      IsHomogeneousModuleGroebnerBasis m kind
        (Submodule.span (MvPolynomial (Fin 1) K) (↑S : Set _)) G d := by
  classical
  let R := MvPolynomial (Fin 1) K
  let M : Submodule R (Fin r → R) := Submodule.span R (↑S : Set _)
  let P : Fin r → ℕ → Prop := fun j k =>
    k ≤ d ∧ ∃ g ∈ M, IsHomogeneousVec g k ∧
      IsModLeadingMonomial m kind g (Finsupp.single 0 k, j)
  let active : Finset (Fin r) := Finset.univ.filter fun j => ∃ k, P j k
  have hact_prop : ∀ j ∈ active, ∃ k, P j k := fun j hj => (Finset.mem_filter.mp hj).2
  let chooseG : (j : Fin r) → (∃ k, P j k) → (Fin r → R) := fun j hj =>
    Classical.choose (Nat.find_spec hj).2
  let G : Finset (Fin r → R) :=
    active.attach.image fun j => chooseG j.1 (hact_prop j.1 j.2)
  have hGcard : G.card ≤ r := by
    calc G.card ≤ active.attach.card := Finset.card_image_le
      _ = active.card := Finset.card_attach
      _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_filter_le _ _
      _ = r := Fintype.card_fin r
  have hGsub : (↑G : Set (Fin r → R)) ⊆ (M : Set _) := by
    intro g hg
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg
    exact (Classical.choose_spec (Nat.find_spec (hact_prop j.1 j.2)).2).1
  have hGhom : ∀ g ∈ G, (∃ k ≤ d, IsHomogeneousVec g k) ∧ vecTotalDegree g ≤ d := by
    intro g hg
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg
    have hj := hact_prop j.1 j.2
    have hkd : Nat.find hj ≤ d := (Nat.find_spec hj).1
    have hspec := Classical.choose_spec (Nat.find_spec hj).2
    refine ⟨⟨Nat.find hj, hkd, hspec.2.1⟩, ?_⟩
    rw [vecTotalDegree, Finset.sup_le_iff]
    intro i _
    exact le_trans (hspec.2.1 i).totalDegree_le hkd
  have hGdiv : ∀ v ∈ M, ∀ tv, IsModLeadingMonomial m kind v tv →
      ∃ g ∈ G, ∃ tg, IsModLeadingMonomial m kind g tg ∧ modMonomialDvd tg tv := by
    intro v hvM tv htv
    let k : ℕ := tv.1 0
    have htv_eq : tv.1 = Finsupp.single 0 k := fin1_eq_single tv.1
    let k' : ℕ := min k d
    let w : Fin r → R := shiftVec k k' v
    have hwM : w ∈ M := shiftVec_mem_of_span S hS hvM k
    have hwhom : IsHomogeneousVec w k' := shiftVec_isHomogeneous k k' v
    have hwlm : IsModLeadingMonomial m kind w (Finsupp.single 0 k', tv.2) := by
      refine ⟨?_, ?_⟩
      · rw [mem_vecSupport_iff, coeff_shiftVec, if_pos rfl, ← htv_eq]
        exact (mem_vecSupport_iff v tv).mp htv.1
      · intro s hs
        rw [mem_vecSupport_iff, coeff_shiftVec] at hs
        split_ifs at hs with hs1
        · have hsmem : (Finsupp.single 0 k, s.2) ∈ vecSupport v :=
            (mem_vecSupport_iff v _).mpr hs
          have hle := htv.2 (Finsupp.single 0 k, s.2) hsmem
          have htv_pair : tv = (Finsupp.single 0 k, tv.2) := Prod.ext htv_eq rfl
          rw [htv_pair] at hle
          have hs2le : s.2 ≤ tv.2 := by
            rcases hle with hlt | heq
            · cases kind with
              | pot =>
                rcases hlt with h1 | ⟨h1, h2⟩
                · exact le_of_lt h1
                · exact absurd h2 (lt_irrefl _)
              | top =>
                rcases hlt with h1 | ⟨_, h2⟩
                · exact absurd h1 (lt_irrefl _)
                · exact le_of_lt h2
            · exact le_of_eq (Prod.mk.inj heq).2
          rcases lt_or_eq_of_le hs2le with hlt | heq
          · left
            cases kind with
            | pot => exact Or.inl hlt
            | top => exact Or.inr ⟨hs1, hlt⟩
          · right
            exact Prod.ext hs1 heq
        · exact absurd rfl hs
    have hjex : ∃ l, P tv.2 l := ⟨k', min_le_right k d, w, hwM, hwhom, hwlm⟩
    have hjact : tv.2 ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ tv.2, hjex⟩
    let kmin := Nat.find hjex
    have hkmin_le : kmin ≤ k' := Nat.find_min' hjex ⟨min_le_right k d, w, hwM, hwhom, hwlm⟩
    have hkmin_le_k : kmin ≤ k := le_trans hkmin_le (min_le_left k d)
    let g := chooseG tv.2 hjex
    have hgG : g ∈ G :=
      Finset.mem_image.mpr ⟨⟨tv.2, hjact⟩, Finset.mem_attach _ _, rfl⟩
    have hglm : IsModLeadingMonomial m kind g (Finsupp.single 0 kmin, tv.2) :=
      (Classical.choose_spec (Nat.find_spec hjex).2).2.2
    refine ⟨g, hgG, (Finsupp.single 0 kmin, tv.2), hglm, rfl, ?_⟩
    rw [htv_eq]
    intro i
    rw [Subsingleton.elim i 0]
    simp [hkmin_le_k]
  exact ⟨G, hGcard, hGsub, span_eq_of_leading_div m kind M G hGsub hGdiv, hGhom, hGdiv⟩

end OMA.P_mo_168638

theorem OMA.solution : type_of% @OMA.S_mo_168638.main :=
  ⟨OMA.P_mo_168638.ideal_to_module_transfer, OMA.P_mo_168638.univariate_sharp_bound⟩
