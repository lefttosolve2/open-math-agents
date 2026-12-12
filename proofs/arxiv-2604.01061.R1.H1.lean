import OMAReductions.R_arxiv_2604_01061_R1
import Mathlib

open scoped BigOperators

namespace OMA.P_arxiv_2604_01061_R1_H1

open OMA.S_arxiv_2604_01061 OMA.R_arxiv_2604_01061_R1

/-! ### Section 1: Sign flips and 2D linear algebra -/

private def flip {n : ℕ} (s : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then !s i else s j

@[simp] private lemma flip_self {n : ℕ} (s : Fin n → Bool) (i : Fin n) :
    flip s i i = !s i := by
  simp [flip]

private lemma flip_ne {n : ℕ} (s : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    flip s i j = s j := by
  simp [flip, h]

@[simp] private lemma flip_flip {n : ℕ} (s : Fin n → Bool) (i : Fin n) :
    flip (flip s i) i = s := by
  ext j
  by_cases h : j = i
  · subst h; simp [flip]
  · simp [flip, h]

private lemma flip_ne_self {n : ℕ} (s : Fin n → Bool) (i : Fin n) :
    flip s i ≠ s := by
  intro h
  have h1 : flip s i i = s i := congrArg (fun f => f i) h
  simp [flip] at h1

private lemma flip_inj {n : ℕ} (i : Fin n) : Function.Injective (fun s : Fin n → Bool => flip s i) := by
  intro s t h
  have := congrArg (fun u => flip u i) h
  simpa using this

private lemma unique_diff_iff_flip {n : ℕ} (s t : Fin n → Bool) (i : Fin n) :
    (s i ≠ t i ∧ ∀ j, s j ≠ t j → j = i) ↔ t = flip s i := by
  constructor
  · rintro ⟨hne, huniq⟩
    ext j
    by_cases h : j = i
    · subst h
      simp only [flip_self]
      cases hsi : s j <;> cases hti : t j <;> simp_all
    · simp only [flip_ne _ h]
      by_contra hne'
      exact h (huniq j (Ne.symm hne'))
  · rintro rfl
    refine ⟨?_, ?_⟩
    · simp [flip]
    · intro j hj
      by_contra h
      exact hj (by simp [flip, h])

private lemma existsUnique_diff_iff_exists_flip {n : ℕ} (s t : Fin n → Bool) :
    (∃! i : Fin n, s i ≠ t i) ↔ ∃ i : Fin n, t = flip s i := by
  constructor
  · rintro ⟨i, hi, huniq⟩
    exact ⟨i, (unique_diff_iff_flip s t i).mp ⟨hi, huniq⟩⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, (unique_diff_iff_flip s (flip s i) i).mpr rfl⟩

private def dot2 (u v : Fin 2 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1

private def det2 (u v : Fin 2 → ℝ) : ℝ := u 0 * v 1 - u 1 * v 0

private def perp (u : Fin 2 → ℝ) : Fin 2 → ℝ := fun k => if k = 0 then -u 1 else u 0

private def normSq (u : Fin 2 → ℝ) : ℝ := u 0 ^ 2 + u 1 ^ 2

private lemma affineForm_eq_dot2 {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (i : Fin n) (x : Fin 2 → ℝ) :
    affineForm normal offset i x = dot2 (normal i) x - offset i := by
  simp [affineForm, dot2, Fin.sum_univ_two]

private lemma dot2_add_right (u x y : Fin 2 → ℝ) :
    dot2 u (x + y) = dot2 u x + dot2 u y := by
  simp only [dot2, Pi.add_apply]; ring

private lemma dot2_smul_right (u : Fin 2 → ℝ) (c : ℝ) (x : Fin 2 → ℝ) :
    dot2 u (c • x) = c * dot2 u x := by
  simp only [dot2, Pi.smul_apply, smul_eq_mul]; ring

private lemma dot2_perp_self (u : Fin 2 → ℝ) : dot2 u (perp u) = 0 := by
  simp only [dot2, perp, Fin.isValue, ↓reduceIte, one_ne_zero]; ring

private lemma dot2_perp_eq_det2 (u v : Fin 2 → ℝ) : dot2 v (perp u) = det2 u v := by
  simp only [dot2, perp, det2, Fin.isValue, ↓reduceIte, one_ne_zero]; ring

private lemma dot2_self (u : Fin 2 → ℝ) : dot2 u u = normSq u := by
  simp only [dot2, normSq]; ring

private lemma normSq_pos_of_gp {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) (i : Fin n) : 0 < normSq (normal i) := by
  have hli := hgp.1 {i} (by simp)
  have hne : normal i ≠ 0 :=
    hli.ne_zero (⟨i, Finset.mem_singleton_self i⟩ : {x // x ∈ ({i} : Finset (Fin n))})
  have h01 : normal i 0 ≠ 0 ∨ normal i 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext k
    fin_cases k <;> simp [h.1, h.2]
  rcases h01 with h0 | h1
  · unfold normSq; positivity
  · unfold normSq; positivity

private lemma det2_ne_zero_of_gp {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) {i j : Fin n} (hij : i ≠ j) :
    det2 (normal i) (normal j) ≠ 0 := by
  intro hdet
  have hli := hgp.1 {i, j} (by rw [Finset.card_pair hij])
  have hdep := Fintype.linearIndependent_iff.mp hli
  -- Either normal i 0 ≠ 0 or normal i 1 ≠ 0
  have hns := normSq_pos_of_gp normal offset hgp i
  have h01 : normal i 0 ≠ 0 ∨ normal i 1 ≠ 0 := by
    by_contra h; push Not at h; unfold normSq at hns; rw [h.1, h.2] at hns; norm_num at hns
  let ci : {x : Fin n // x ∈ ({i, j} : Finset (Fin n))} := ⟨i, by simp⟩
  let cj : {x : Fin n // x ∈ ({i, j} : Finset (Fin n))} := ⟨j, by simp⟩
  have hcij : ci ≠ cj := fun h => hij (congrArg Subtype.val h)
  have huniv : (Finset.univ : Finset {x : Fin n // x ∈ ({i, j} : Finset (Fin n))}) = {ci, cj} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, ci, cj,
      Subtype.mk.injEq]
    simpa using hx
  rcases h01 with hi0 | hi1
  · let g : {x : Fin n // x ∈ ({i, j} : Finset (Fin n))} → ℝ :=
      fun x => if x = ci then normal j 0 else -normal i 0
    have hsum : ∑ x, g x • normal x.val = 0 := by
      rw [huniv, Finset.sum_pair hcij]
      ext k
      fin_cases k
      · simp [g, ci, cj, hcij.symm]; ring
      · simp [g, ci, cj, hcij.symm]; unfold det2 at hdet; linarith
    have hgj := hdep g hsum cj
    simp [g, hcij.symm] at hgj
    exact hi0 hgj
  · let g : {x : Fin n // x ∈ ({i, j} : Finset (Fin n))} → ℝ :=
      fun x => if x = ci then normal j 1 else -normal i 1
    have hsum : ∑ x, g x • normal x.val = 0 := by
      rw [huniv, Finset.sum_pair hcij]
      ext k
      fin_cases k
      · simp [g, ci, cj, hcij.symm]; unfold det2 at hdet; linarith
      · simp [g, ci, cj, hcij.symm]; ring
    have hgj := hdep g hsum cj
    simp [g, hcij.symm] at hgj
    exact hi1 hgj

private noncomputable def interPt {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (i j : Fin n) : Fin 2 → ℝ :=
  fun k =>
    if k = 0 then (offset i * normal j 1 - offset j * normal i 1) / det2 (normal i) (normal j)
    else (normal i 0 * offset j - normal j 0 * offset i) / det2 (normal i) (normal j)

private lemma affineForm_interPt_left {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) {i j : Fin n} (hij : i ≠ j) :
    affineForm normal offset i (interPt normal offset i j) = 0 := by
  have hd := det2_ne_zero_of_gp normal offset hgp hij
  rw [affineForm_eq_dot2]
  simp only [dot2, interPt, Fin.isValue, ↓reduceIte, one_ne_zero]
  field_simp [hd]
  unfold det2; ring

private lemma affineForm_interPt_right {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) {i j : Fin n} (hij : i ≠ j) :
    affineForm normal offset j (interPt normal offset i j) = 0 := by
  have hd := det2_ne_zero_of_gp normal offset hgp hij
  rw [affineForm_eq_dot2]
  simp only [dot2, interPt, Fin.isValue, ↓reduceIte, one_ne_zero]
  field_simp [hd]
  unfold det2; ring

private lemma affineForm_interPt_ne_zero {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) {i j k : Fin n} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    affineForm normal offset k (interPt normal offset i j) ≠ 0 := by
  intro h0
  have hcard : ({i, j, k} : Finset (Fin n)).card = 2 + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hkj.symm]
    simp [hij, hki.symm]
  apply hgp.2 {i, j, k} hcard
  refine ⟨interPt normal offset i j, ?_⟩
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact affineForm_interPt_left normal offset hgp hij
  · exact affineForm_interPt_right normal offset hgp hij
  · exact h0

private lemma four_chambers_around_inter {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) {i j : Fin n} (hij : i ≠ j) (si sj : Bool) :
    let p := interPt normal offset i j
    let s : Fin n → Bool := fun k =>
      if k = i then si else if k = j then sj else decide (0 < affineForm normal offset k p)
    s ∈ chambers normal offset := by
  intro p s
  classical
  have hd := det2_ne_zero_of_gp normal offset hgp hij
  let u : Fin 2 → ℝ := (-1 / det2 (normal i) (normal j)) • perp (normal j)
  let v : Fin 2 → ℝ := (1 / det2 (normal i) (normal j)) • perp (normal i)
  have hiu : dot2 (normal i) u = 1 := by
    simp only [u, dot2_smul_right, dot2_perp_eq_det2]
    have hdet_swap : det2 (normal j) (normal i) = -det2 (normal i) (normal j) := by
      unfold det2; ring
    rw [hdet_swap]; field_simp [hd]
  have hju : dot2 (normal j) u = 0 := by
    simp only [u, dot2_smul_right, dot2_perp_self, mul_zero]
  have hiv : dot2 (normal i) v = 0 := by
    simp only [v, dot2_smul_right, dot2_perp_self, mul_zero]
  have hjv : dot2 (normal j) v = 1 := by
    simp only [v, dot2_smul_right, dot2_perp_eq_det2]; field_simp [hd]
  -- Choose ε > 0 small enough that for all k ∉ {i, j}, ε * (|dot2 (normal k) u| + |dot2 (normal k) v|) < |affineForm k p|
  let K : Finset (Fin n) := Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j)
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ k ∈ K,
      ε * (|dot2 (normal k) u| + |dot2 (normal k) v|) < |affineForm normal offset k p| := by
    by_cases hK : K.Nonempty
    · let bound : Fin n → ℝ := fun k =>
        |affineForm normal offset k p| / (|dot2 (normal k) u| + |dot2 (normal k) v| + 1)
      obtain ⟨k₀, hk₀, hk₀_min⟩ := Finset.exists_min_image K bound hK
      have hpos_k0 : 0 < bound k₀ := by
        have hk₀' := (Finset.mem_filter.mp hk₀).2
        have hne0 := affineForm_interPt_ne_zero normal offset hgp hij hk₀'.1 hk₀'.2
        have hnum : 0 < |affineForm normal offset k₀ p| := abs_pos.mpr hne0
        have hden : 0 < |dot2 (normal k₀) u| + |dot2 (normal k₀) v| + 1 := by positivity
        exact div_pos hnum hden
      refine ⟨bound k₀, hpos_k0, ?_⟩
      intro k hk
      have hle : bound k₀ ≤ bound k := hk₀_min k hk
      have hden : 0 < |dot2 (normal k) u| + |dot2 (normal k) v| + 1 := by positivity
      have h1 : bound k₀ * (|dot2 (normal k) u| + |dot2 (normal k) v| + 1) ≤ |affineForm normal offset k p| := by
        calc bound k₀ * (|dot2 (normal k) u| + |dot2 (normal k) v| + 1)
            ≤ bound k * (|dot2 (normal k) u| + |dot2 (normal k) v| + 1) :=
              mul_le_mul_of_nonneg_right hle hden.le
          _ = |affineForm normal offset k p| := by
              dsimp only [bound]; field_simp [hden.ne']
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hK
      exact ⟨1, zero_lt_one, by simp [hK]⟩
  obtain ⟨ε, hε_pos, hε_lt⟩ := hε_ex
  let sgni : ℝ := if si then 1 else -1
  let sgnj : ℝ := if sj then 1 else -1
  let x : Fin 2 → ℝ := p + (sgni * ε) • u + (sgnj * ε) • v
  unfold chambers
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ s, x, ?_⟩
  intro k
  have haff_x : affineForm normal offset k x =
      affineForm normal offset k p + sgni * ε * dot2 (normal k) u + sgnj * ε * dot2 (normal k) v := by
    simp only [x, affineForm_eq_dot2, dot2_add_right, dot2_smul_right]; ring
  rw [haff_x]
  by_cases hki : k = i
  · subst hki
    rw [affineForm_interPt_left normal offset hgp hij, hiu, hiv]
    simp only [s, ↓reduceIte, sgni]
    cases si <;> simp [hε_pos]
  · by_cases hkj : k = j
    · subst hkj
      rw [affineForm_interPt_right normal offset hgp hij, hju, hjv]
      simp only [s, hki, ↓reduceIte, sgnj]
      cases sj <;> simp [hε_pos]
    · have hkK : k ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, hkj⟩
      have hlt := hε_lt k hkK
      have hne0 := affineForm_interPt_ne_zero normal offset hgp hij hki hkj
      have hdiff : |sgni * ε * dot2 (normal k) u + sgnj * ε * dot2 (normal k) v| ≤
          ε * (|dot2 (normal k) u| + |dot2 (normal k) v|) := by
        have hsi_abs : |sgni| = 1 := by dsimp only [sgni]; split_ifs <;> simp
        have hsj_abs : |sgnj| = 1 := by dsimp only [sgnj]; split_ifs <;> simp
        calc |sgni * ε * dot2 (normal k) u + sgnj * ε * dot2 (normal k) v|
            ≤ |sgni * ε * dot2 (normal k) u| + |sgnj * ε * dot2 (normal k) v| := abs_add_le _ _
          _ = ε * (|dot2 (normal k) u| + |dot2 (normal k) v|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, hsi_abs, hsj_abs, abs_of_pos hε_pos]; ring
      have hstrict : |sgni * ε * dot2 (normal k) u + sgnj * ε * dot2 (normal k) v| <
          |affineForm normal offset k p| := lt_of_le_of_lt hdiff hlt
      simp only [s, hki, hkj, ↓reduceIte]
      split_ifs with hpos
      · have hp : 0 < affineForm normal offset k p := of_decide_eq_true hpos
        rw [abs_of_pos hp] at hstrict
        have := (abs_lt.mp hstrict).1
        linarith
      · have hle : affineForm normal offset k p ≤ 0 := not_lt.mp (by simpa using hpos)
        have hn : affineForm normal offset k p < 0 := lt_of_le_of_ne hle hne0
        rw [abs_of_neg hn] at hstrict
        have := (abs_lt.mp hstrict).2
        linarith

private lemma gp_comp_emb {m n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) (f : Fin m ↪ Fin n) :
    GeneralPosition (normal ∘ f) (offset ∘ f) := by
  constructor
  · intro I hI
    have hcard : (I.map f).card ≤ 2 := by simpa using hI
    have hli := hgp.1 (I.map f) hcard
    let e : {i : Fin m // i ∈ I} → {j : Fin n // j ∈ I.map f} :=
      fun ⟨i, hi⟩ => ⟨f i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
    have he_inj : Function.Injective e := by
      rintro ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ h
      exact Subtype.ext (f.injective (congrArg Subtype.val h))
    have hcomp : (fun i : {i : Fin m // i ∈ I} => (normal ∘ f) i.val) =
        (fun j : {j : Fin n // j ∈ I.map f} => normal j.val) ∘ e := by
      ext ⟨i, hi⟩ k; rfl
    rw [hcomp]
    exact hli.comp e he_inj
  · intro I hI
    have hcard : (I.map f).card = 2 + 1 := by simpa using hI
    intro ⟨x, hx⟩
    apply hgp.2 (I.map f) hcard
    refine ⟨x, ?_⟩
    intro j hj
    rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
    exact hx i hi

/-! ### Section 2: 1D line parametrization and segments along a line -/

private noncomputable def basePt {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (i : Fin n) : Fin 2 → ℝ :=
  (offset i / normSq (normal i)) • normal i

private noncomputable def linePt {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (i : Fin n) (t : ℝ) : Fin 2 → ℝ :=
  basePt normal offset i + t • perp (normal i)

private lemma affineForm_linePt_self {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) (i : Fin n) (t : ℝ) :
    affineForm normal offset i (linePt normal offset i t) = 0 := by
  have hns := (normSq_pos_of_gp normal offset hgp i).ne'
  rw [affineForm_eq_dot2, linePt, dot2_add_right, basePt, dot2_smul_right, dot2_self,
    dot2_smul_right, dot2_perp_self]
  field_simp [hns]
  ring

private noncomputable def lineRoot {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  -(affineForm normal offset j (basePt normal offset i)) / det2 (normal i) (normal j)

private lemma affineForm_linePt_other {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    affineForm normal offset j (linePt normal offset i t) =
      det2 (normal i) (normal j) * (t - lineRoot normal offset i j) := by
  have hd := det2_ne_zero_of_gp normal offset hgp hij
  rw [affineForm_eq_dot2, linePt, dot2_add_right, dot2_smul_right, dot2_perp_eq_det2, lineRoot,
    affineForm_eq_dot2]
  field_simp [hd]
  ring

private lemma lineRoot_inj {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) (i : Fin n) {j₁ j₂ : Fin n}
    (h₁ : j₁ ≠ i) (h₂ : j₂ ≠ i)
    (heq : lineRoot normal offset i j₁ = lineRoot normal offset i j₂) : j₁ = j₂ := by
  by_contra hne
  have hcard : ({i, j₁, j₂} : Finset (Fin n)).card = 2 + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
    simp [h₁.symm, h₂.symm]
  apply hgp.2 {i, j₁, j₂} hcard
  refine ⟨linePt normal offset i (lineRoot normal offset i j₁), ?_⟩
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact affineForm_linePt_self normal offset hgp m _
  · rw [affineForm_linePt_other normal offset hgp h₁.symm]; ring
  · rw [affineForm_linePt_other normal offset hgp h₂.symm, ← heq]; ring

private lemma linePt_surj {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) (i : Fin n) (z : Fin 2 → ℝ)
    (hz : affineForm normal offset i z = 0) :
    ∃ t : ℝ, linePt normal offset i t = z := by
  have hns := (normSq_pos_of_gp normal offset hgp i).ne'
  let t : ℝ := dot2 (z - basePt normal offset i) (perp (normal i)) / normSq (normal i)
  refine ⟨t, ?_⟩
  have hz' : dot2 (normal i) z = offset i := by
    rw [affineForm_eq_dot2] at hz; linarith
  have hb' : dot2 (normal i) (basePt normal offset i) = offset i := by
    rw [basePt, dot2_smul_right, dot2_self]; field_simp [hns]
  have horth : normal i 0 * (z 0 - basePt normal offset i 0) +
      normal i 1 * (z 1 - basePt normal offset i 1) = 0 := by
    unfold dot2 at hz' hb'; linarith
  ext k
  fin_cases k
  · show basePt normal offset i 0 + t * perp (normal i) 0 = z 0
    simp only [perp, Fin.isValue, ↓reduceIte, t, dot2, Pi.sub_apply, one_ne_zero]
    field_simp [hns]
    unfold normSq
    linear_combination -normal i 0 * horth
  · show basePt normal offset i 1 + t * perp (normal i) 1 = z 1
    simp only [perp, Fin.isValue, ↓reduceIte, one_ne_zero, t, dot2, Pi.sub_apply]
    field_simp [hns]
    unfold normSq
    linear_combination -normal i 1 * horth

private lemma linePt_mem_chambers {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) (i : Fin n) (t : ℝ)
    (hav : ∀ j : Fin n, j ≠ i → t ≠ lineRoot normal offset i j) (σ : Bool) :
    (fun j => if j = i then σ else decide (0 < affineForm normal offset j (linePt normal offset i t)))
      ∈ chambers normal offset := by
  classical
  let p := linePt normal offset i t
  let s : Fin n → Bool := fun j => if j = i then σ else decide (0 < affineForm normal offset j p)
  have hns := normSq_pos_of_gp normal offset hgp i
  let K : Finset (Fin n) := Finset.univ.erase i
  have hne_p : ∀ j ∈ K, affineForm normal offset j p ≠ 0 := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [affineForm_linePt_other normal offset hgp hji.symm]
    exact mul_ne_zero (det2_ne_zero_of_gp normal offset hgp hji.symm) (sub_ne_zero.mpr (hav j hji))
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ j ∈ K,
      ε * |dot2 (normal j) (normal i)| < |affineForm normal offset j p| := by
    by_cases hK : K.Nonempty
    · let bound : Fin n → ℝ := fun j =>
        |affineForm normal offset j p| / (|dot2 (normal j) (normal i)| + 1)
      obtain ⟨j₀, hj₀, hj₀_min⟩ := Finset.exists_min_image K bound hK
      have hpos : 0 < bound j₀ :=
        div_pos (abs_pos.mpr (hne_p j₀ hj₀)) (by positivity)
      refine ⟨bound j₀, hpos, ?_⟩
      intro j hj
      have hle := hj₀_min j hj
      have hden : 0 < |dot2 (normal j) (normal i)| + 1 := by positivity
      have h1 : bound j₀ * (|dot2 (normal j) (normal i)| + 1) ≤ |affineForm normal offset j p| := by
        calc bound j₀ * (|dot2 (normal j) (normal i)| + 1)
            ≤ bound j * (|dot2 (normal j) (normal i)| + 1) := mul_le_mul_of_nonneg_right hle hden.le
          _ = |affineForm normal offset j p| := by dsimp only [bound]; field_simp [hden.ne']
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hK
      exact ⟨1, zero_lt_one, by simp [hK]⟩
  obtain ⟨ε, hε_pos, hε_lt⟩ := hε_ex
  let sgn : ℝ := if σ then 1 else -1
  let x : Fin 2 → ℝ := p + (sgn * ε) • normal i
  unfold chambers
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ s, x, ?_⟩
  intro j
  have haff_x : affineForm normal offset j x =
      affineForm normal offset j p + sgn * ε * dot2 (normal j) (normal i) := by
    simp only [x, affineForm_eq_dot2, dot2_add_right, dot2_smul_right]; ring
  rw [haff_x]
  by_cases hji : j = i
  · subst hji
    rw [affineForm_linePt_self normal offset hgp j t, dot2_self]
    simp only [↓reduceIte, sgn]
    cases σ <;> simp [mul_pos hε_pos hns]
  · have hjK : j ∈ K := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    have hlt := hε_lt j hjK
    have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> simp
    have hstrict : |sgn * ε * dot2 (normal j) (normal i)| < |affineForm normal offset j p| := by
      rw [abs_mul, abs_mul, hsgn_abs, abs_of_pos hε_pos, one_mul]; exact hlt
    simp only [hji, ↓reduceIte]
    split_ifs with hpos
    · have hp : 0 < affineForm normal offset j p := of_decide_eq_true hpos
      rw [abs_of_pos hp] at hstrict
      linarith [(abs_lt.mp hstrict).1]
    · have hle : affineForm normal offset j p ≤ 0 := not_lt.mp (by simpa using hpos)
      have hn : affineForm normal offset j p < 0 := lt_of_le_of_ne hle (hne_p j hjK)
      rw [abs_of_neg hn] at hstrict
      linarith [(abs_lt.mp hstrict).2]

private noncomputable def lineChamber {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (i : Fin n) (t : ℝ) (σ : Bool) : Fin n → Bool :=
  fun j => if j = i then σ else decide (0 < affineForm normal offset j (linePt normal offset i t))

private lemma exists_linePt_of_adj_across {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) {i : Fin n} {c : Fin n → Bool}
    (hc : c ∈ chambers normal offset) (hfc : flip c i ∈ chambers normal offset) :
    ∃ t : ℝ, (∀ j : Fin n, j ≠ i → t ≠ lineRoot normal offset i j) ∧
      c = lineChamber normal offset i t (c i) := by
  classical
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hc).2
  obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hfc).2
  have hxi := hx i
  have hyi := hy i
  simp only [flip_self] at hyi
  have hdiff : affineForm normal offset i x - affineForm normal offset i y ≠ 0 := by
    cases hci : c i <;> simp [hci] at hxi hyi <;> linarith
  let lam : ℝ := affineForm normal offset i x / (affineForm normal offset i x - affineForm normal offset i y)
  have hlam0 : 0 < lam := by
    dsimp only [lam]
    cases hci : c i <;> simp [hci] at hxi hyi
    · exact div_pos_of_neg_of_neg hxi (by linarith)
    · exact div_pos hxi (by linarith)
  have hlam1 : lam < 1 := by
    dsimp only [lam]
    cases hci : c i <;> simp [hci] at hxi hyi
    · rw [div_lt_one_of_neg (by linarith)]; linarith
    · rw [div_lt_one (by linarith)]; linarith
  let z : Fin 2 → ℝ := (1 - lam) • x + lam • y
  have haff_z : ∀ j : Fin n, affineForm normal offset j z =
      (1 - lam) * affineForm normal offset j x + lam * affineForm normal offset j y := by
    intro j
    simp only [z, affineForm_eq_dot2, dot2_add_right, dot2_smul_right]; ring
  have hzi : affineForm normal offset i z = 0 := by
    rw [haff_z i]; dsimp only [lam]; field_simp [hdiff]; ring
  obtain ⟨t, ht⟩ := linePt_surj normal offset hgp i z hzi
  have hz_sign : ∀ j : Fin n, j ≠ i →
      if c j then 0 < affineForm normal offset j (linePt normal offset i t)
      else affineForm normal offset j (linePt normal offset i t) < 0 := by
    intro j hji
    rw [ht, haff_z j]
    have hxj := hx j
    have hyj := hy j
    rw [flip_ne c hji] at hyj
    cases hcj : c j <;> simp only [hcj, Bool.false_eq_true, ↓reduceIte] at hxj hyj ⊢
    · have h1 : (1 - lam) * affineForm normal offset j x < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hxj
      have h2 : lam * affineForm normal offset j y < 0 :=
        mul_neg_of_pos_of_neg hlam0 hyj
      linarith
    · have h1 : 0 < (1 - lam) * affineForm normal offset j x := mul_pos (by linarith) hxj
      have h2 : 0 < lam * affineForm normal offset j y := mul_pos hlam0 hyj
      linarith
  refine ⟨t, ?_, ?_⟩
  · intro j hji heq
    have hs := hz_sign j hji
    have h0 : affineForm normal offset j (linePt normal offset i t) = 0 := by
      rw [affineForm_linePt_other normal offset hgp hji.symm, heq]; ring
    cases hcj : c j <;> simp [hcj, h0] at hs
  · ext j
    by_cases hji : j = i
    · subst hji; simp [lineChamber]
    · simp only [lineChamber, hji, ↓reduceIte]
      have hs := hz_sign j hji
      cases hcj : c j <;> simp [hcj] at hs ⊢
      · exact hs.le
      · exact hs

private noncomputable def rootRank {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (i : Fin n) (t : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j : Fin n => j ≠ i ∧ lineRoot normal offset i j < t)).card

private lemma rootRank_lt {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (i : Fin n) (t : ℝ) : rootRank normal offset i t < n := by
  classical
  unfold rootRank
  have hsub : Finset.univ.filter (fun j : Fin n => j ≠ i ∧ lineRoot normal offset i j < t) ⊆
      Finset.univ.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.1, Finset.mem_univ j⟩
  have hle := Finset.card_le_card hsub
  have hcard : (Finset.univ.erase i).card = n - 1 := by simp
  have hpos : 0 < n := Fin.pos i
  omega

private lemma mul_pos_iff_neg_left {a b : ℝ} (ha : a < 0) : 0 < a * b ↔ b < 0 :=
  ⟨fun h => by nlinarith, fun h => mul_pos_of_neg_of_neg ha h⟩

private lemma lineChamber_eq_of_rootRank_eq {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) (i : Fin n) {t₁ t₂ : ℝ}
    (h₁ : ∀ j : Fin n, j ≠ i → t₁ ≠ lineRoot normal offset i j)
    (h₂ : ∀ j : Fin n, j ≠ i → t₂ ≠ lineRoot normal offset i j)
    (hr : rootRank normal offset i t₁ = rootRank normal offset i t₂) (σ : Bool) :
    lineChamber normal offset i t₁ σ = lineChamber normal offset i t₂ σ := by
  classical
  let S₁ := Finset.univ.filter (fun j : Fin n => j ≠ i ∧ lineRoot normal offset i j < t₁)
  let S₂ := Finset.univ.filter (fun j : Fin n => j ≠ i ∧ lineRoot normal offset i j < t₂)
  have hSeq : S₁ = S₂ := by
    rcases le_total t₁ t₂ with hle | hle
    · have hsub : S₁ ⊆ S₂ := by
        intro j hj
        rcases Finset.mem_filter.mp hj with ⟨_, hji, hlt⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, lt_of_lt_of_le hlt hle⟩
      exact Finset.eq_of_subset_of_card_le hsub (by simpa [rootRank, S₁, S₂] using hr.ge)
    · have hsub : S₂ ⊆ S₁ := by
        intro j hj
        rcases Finset.mem_filter.mp hj with ⟨_, hji, hlt⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, lt_of_lt_of_le hlt hle⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by simpa [rootRank, S₁, S₂] using hr.le)).symm
  ext j
  by_cases hji : j = i
  · subst hji; simp [lineChamber]
  · simp only [lineChamber, hji, ↓reduceIte]
    have hiff : lineRoot normal offset i j < t₁ ↔ lineRoot normal offset i j < t₂ := by
      have hm : j ∈ S₁ ↔ j ∈ S₂ := by rw [hSeq]
      simpa [S₁, S₂, hji] using hm
    have ha1 := affineForm_linePt_other normal offset hgp (Ne.symm hji) t₁
    have ha2 := affineForm_linePt_other normal offset hgp (Ne.symm hji) t₂
    rw [ha1, ha2]
    have hd := det2_ne_zero_of_gp normal offset hgp (Ne.symm hji)
    have hiff' : 0 < det2 (normal i) (normal j) * (t₁ - lineRoot normal offset i j) ↔
        0 < det2 (normal i) (normal j) * (t₂ - lineRoot normal offset i j) := by
      rcases lt_or_gt_of_ne hd with hdn | hdp
      · rw [mul_pos_iff_neg_left hdn, mul_pos_iff_neg_left hdn]
        constructor <;> intro h
        · by_contra h'; push Not at h'
          have hlt : lineRoot normal offset i j < t₂ :=
            lt_of_le_of_ne (by linarith) (Ne.symm (h₂ j hji))
          have := hiff.mpr hlt; linarith
        · by_contra h'; push Not at h'
          have hlt : lineRoot normal offset i j < t₁ :=
            lt_of_le_of_ne (by linarith) (Ne.symm (h₁ j hji))
          have := hiff.mp hlt; linarith
      · rw [mul_pos_iff_of_pos_left hdp, mul_pos_iff_of_pos_left hdp]
        simpa [sub_pos] using hiff
    exact decide_eq_decide.mpr hiff'

private lemma rootRank_eq_of_lineChamber_eq {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) (i : Fin n) {t₁ t₂ : ℝ}
    (h₁ : ∀ j : Fin n, j ≠ i → t₁ ≠ lineRoot normal offset i j)
    (h₂ : ∀ j : Fin n, j ≠ i → t₂ ≠ lineRoot normal offset i j)
    {σ₁ σ₂ : Bool}
    (heq : ∀ j : Fin n, j ≠ i → lineChamber normal offset i t₁ σ₁ j = lineChamber normal offset i t₂ σ₂ j) :
    rootRank normal offset i t₁ = rootRank normal offset i t₂ := by
  classical
  unfold rootRank
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hji : j = i
  · simp [hji]
  · simp only [ne_eq, hji, not_false_eq_true, true_and]
    have hj := heq j hji
    simp only [lineChamber, hji, ↓reduceIte, decide_eq_decide] at hj
    rw [affineForm_linePt_other normal offset hgp (Ne.symm hji) t₁,
        affineForm_linePt_other normal offset hgp (Ne.symm hji) t₂] at hj
    have hd := det2_ne_zero_of_gp normal offset hgp (Ne.symm hji)
    rcases lt_or_gt_of_ne hd with hdn | hdp
    · rw [mul_pos_iff_neg_left hdn, mul_pos_iff_neg_left hdn] at hj
      constructor <;> intro h
      · by_contra h'; push Not at h'
        have hlt : t₂ - lineRoot normal offset i j < 0 := sub_lt_zero.mpr (lt_of_le_of_ne h' (h₂ j hji))
        have := hj.mpr hlt; linarith
      · by_contra h'; push Not at h'
        have hlt : t₁ - lineRoot normal offset i j < 0 := sub_lt_zero.mpr (lt_of_le_of_ne h' (h₁ j hji))
        have := hj.mp hlt; linarith
    · rw [mul_pos_iff_of_pos_left hdp, mul_pos_iff_of_pos_left hdp] at hj
      simpa [sub_pos] using hj

private lemma exists_t_with_rootRank {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) (i : Fin n) (r : ℕ) (hr : r < n) :
    ∃ t : ℝ, (∀ j : Fin n, j ≠ i → t ≠ lineRoot normal offset i j) ∧
      rootRank normal offset i t = r := by
  classical
  let E : Finset (Fin n) := Finset.univ.erase i
  let R : Finset ℝ := E.image (lineRoot normal offset i)
  have hEcard : E.card = n - 1 := by simp [E]
  have hRcard : R.card = n - 1 := by
    rw [Finset.card_image_of_injOn]
    · exact hEcard
    · intro j₁ hj₁ j₂ hj₂ h
      exact lineRoot_inj normal offset hgp i (Finset.mem_erase.mp hj₁).1 (Finset.mem_erase.mp hj₂).1 h
  have hrank_eq : ∀ t : ℝ, rootRank normal offset i t = (R.filter (· < t)).card := by
    intro t
    unfold rootRank
    have hbij : Finset.univ.filter (fun j : Fin n => j ≠ i ∧ lineRoot normal offset i j < t) =
        E.filter (fun j => lineRoot normal offset i j < t) := by
      ext j; simp [E]
    rw [hbij]
    symm
    rw [show R.filter (· < t) = (E.filter (fun j => lineRoot normal offset i j < t)).image (lineRoot normal offset i) by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, R]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hlt⟩; exact ⟨a, ⟨ha, hlt⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hlt⟩]
    apply Finset.card_image_of_injOn
    intro j₁ hj₁ j₂ hj₂ h
    exact lineRoot_inj normal offset hgp i
      (Finset.mem_erase.mp (Finset.mem_filter.mp hj₁).1).1
      (Finset.mem_erase.mp (Finset.mem_filter.mp hj₂).1).1 h
  by_cases hn1 : n - 1 = 0
  · have hr0 : r = 0 := by omega
    subst hr0
    refine ⟨0, ?_, ?_⟩
    · intro j hji
      have hmem : j ∈ E := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      have : E.card > 0 := Finset.card_pos.mpr ⟨j, hmem⟩
      omega
    · rw [hrank_eq]
      have hR0 : R = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [hR0]
  · let emb : Fin (n - 1) ↪o ℝ := R.orderEmbOfFin hRcard
    have hrange : ∀ x, x ∈ R ↔ ∃ k : Fin (n - 1), emb k = x := by
      intro x
      constructor
      · intro hx
        have := Finset.range_orderEmbOfFin R hRcard
        have hx' : x ∈ Set.range emb := by rw [this]; exact hx
        exact hx'
      · rintro ⟨k, rfl⟩
        exact Finset.orderEmbOfFin_mem R hRcard k
    by_cases hr0 : r = 0
    · subst hr0
      let t := emb ⟨0, by omega⟩ - 1
      refine ⟨t, ?_, ?_⟩
      · intro j hji heq
        have hmem : lineRoot normal offset i j ∈ R :=
          Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        rcases (hrange _).mp hmem with ⟨k, hk⟩
        have hle : emb ⟨0, by omega⟩ ≤ emb k := emb.monotone (Nat.zero_le k.val)
        linarith
      · rw [hrank_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx
        rcases (hrange x).mp hx with ⟨k, rfl⟩
        have hle : emb ⟨0, by omega⟩ ≤ emb k := emb.monotone (Nat.zero_le k.val)
        linarith
    · by_cases hrtop : r = n - 1
      · subst hrtop
        let t := emb ⟨n - 2, by omega⟩ + 1
        refine ⟨t, ?_, ?_⟩
        · intro j hji heq
          have hmem : lineRoot normal offset i j ∈ R :=
            Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          rcases (hrange _).mp hmem with ⟨k, hk⟩
          have hklt : k.val < n - 1 := k.isLt
          have hle : emb k ≤ emb ⟨n - 2, by omega⟩ := emb.monotone (by show k.val ≤ n - 2; omega)
          dsimp only [t] at heq; linarith
        · rw [hrank_eq]
          have hall : R.filter (· < t) = R := by
            rw [Finset.filter_eq_self]
            intro x hx
            rcases (hrange x).mp hx with ⟨k, rfl⟩
            have hklt : k.val < n - 1 := k.isLt
            have hle : emb k ≤ emb ⟨n - 2, by omega⟩ := emb.monotone (by show k.val ≤ n - 2; omega)
            dsimp only [t]; linarith
          rw [hall, hRcard]
      · let t := (emb ⟨r - 1, by omega⟩ + emb ⟨r, by omega⟩) / 2
        have hlt_mid : emb ⟨r - 1, by omega⟩ < emb ⟨r, by omega⟩ :=
          emb.strictMono (by show r - 1 < r; omega)
        refine ⟨t, ?_, ?_⟩
        · intro j hji heq
          have hmem : lineRoot normal offset i j ∈ R :=
            Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          rcases (hrange _).mp hmem with ⟨k, hk⟩
          by_cases hklt : k.val < r
          · have hle : emb k ≤ emb ⟨r - 1, by omega⟩ := emb.monotone (by show k.val ≤ r - 1; omega)
            dsimp only [t] at heq; linarith
          · have hge : emb ⟨r, by omega⟩ ≤ emb k := emb.monotone (by show r ≤ k.val; omega)
            dsimp only [t] at heq; linarith
        · rw [hrank_eq]
          have hfilt : R.filter (· < t) =
              (Finset.univ.filter (fun k : Fin (n - 1) => k.val < r)).image emb := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hx, hxlt⟩
              rcases (hrange x).mp hx with ⟨k, rfl⟩
              refine ⟨k, ?_, rfl⟩
              by_contra hge
              have hle : emb ⟨r, by omega⟩ ≤ emb k := emb.monotone (by show r ≤ k.val; omega)
              dsimp only [t] at hxlt; linarith
            · rintro ⟨k, hk, rfl⟩
              refine ⟨Finset.orderEmbOfFin_mem R hRcard k, ?_⟩
              have hle : emb k ≤ emb ⟨r - 1, by omega⟩ := emb.monotone (by show k.val ≤ r - 1; omega)
              dsimp only [t]; linarith
          rw [hfilt, Finset.card_image_of_injective _ emb.injective]
          have hbi : (Finset.univ.filter (fun k : Fin (n - 1) => k.val < r)).image Fin.val =
              Finset.range r := by
            ext m
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
            constructor
            · rintro ⟨k, hk, rfl⟩; exact hk
            · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, hbi, Finset.card_range]

private noncomputable def segChamber {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) (i : Fin n) (r : Fin n) (σ : Bool) : Fin n → Bool :=
  lineChamber normal offset i
    (exists_t_with_rootRank normal offset hgp i r.val r.isLt).choose σ

private lemma segChamber_eq_lineChamber {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) (i : Fin n) (r : Fin n) (σ : Bool) {t : ℝ}
    (hav : ∀ j : Fin n, j ≠ i → t ≠ lineRoot normal offset i j)
    (hr : rootRank normal offset i t = r.val) :
    segChamber normal offset hgp i r σ = lineChamber normal offset i t σ := by
  have hspec := (exists_t_with_rootRank normal offset hgp i r.val r.isLt).choose_spec
  exact lineChamber_eq_of_rootRank_eq normal offset hgp i hspec.1 hav (hspec.2.trans hr.symm) σ

private lemma segChamber_mem {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) (i : Fin n) (r : Fin n) (σ : Bool) :
    segChamber normal offset hgp i r σ ∈ chambers normal offset := by
  have hspec := (exists_t_with_rootRank normal offset hgp i r.val r.isLt).choose_spec
  exact linePt_mem_chambers normal offset hgp i _ hspec.1 σ

private lemma segChamber_self {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) (i : Fin n) (r : Fin n) (σ : Bool) :
    segChamber normal offset hgp i r σ i = σ := by
  simp [segChamber, lineChamber]

private lemma flip_segChamber_self {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) (i : Fin n) (r : Fin n) (σ : Bool) :
    flip (segChamber normal offset hgp i r σ) i = segChamber normal offset hgp i r (!σ) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [segChamber, lineChamber]
  · simp [flip_ne _ hji, segChamber, lineChamber, hji]

private lemma segChamber_inj_rank {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) (i : Fin n) {r₁ r₂ : Fin n} {σ₁ σ₂ : Bool}
    (h : ∀ j : Fin n, j ≠ i → segChamber normal offset hgp i r₁ σ₁ j = segChamber normal offset hgp i r₂ σ₂ j) :
    r₁ = r₂ := by
  have h1 := (exists_t_with_rootRank normal offset hgp i r₁.val r₁.isLt).choose_spec
  have h2 := (exists_t_with_rootRank normal offset hgp i r₂.val r₂.isLt).choose_spec
  have hr := rootRank_eq_of_lineChamber_eq normal offset hgp i h1.1 h2.1 h
  exact Fin.ext (h1.2.symm.trans (hr.trans h2.2))

private lemma exists_segChamber_of_adj {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) {i : Fin n} {c : Fin n → Bool}
    (hc : c ∈ chambers normal offset) (hfc : flip c i ∈ chambers normal offset) :
    ∃ r : Fin n, c = segChamber normal offset hgp i r (c i) := by
  obtain ⟨t, hav, hceq⟩ := exists_linePt_of_adj_across normal offset hgp hc hfc
  let r : Fin n := ⟨rootRank normal offset i t, rootRank_lt normal offset i t⟩
  refine ⟨r, ?_⟩
  rw [segChamber_eq_lineChamber normal offset hgp i r (c i) hav rfl]
  exact hceq

private lemma segChamber_succ_eq_flip {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) (i : Fin n) {r : ℕ} (hr : r + 1 < n) :
    ∃ j : Fin n, j ≠ i ∧
      ∀ σ : Bool,
        segChamber normal offset hgp i ⟨r + 1, hr⟩ σ =
          flip (segChamber normal offset hgp i ⟨r, by omega⟩ σ) j := by
  classical
  have h1 := (exists_t_with_rootRank normal offset hgp i r (by omega)).choose_spec
  have h2 := (exists_t_with_rootRank normal offset hgp i (r + 1) hr).choose_spec
  set t₁ := (exists_t_with_rootRank normal offset hgp i r (by omega)).choose
  set t₂ := (exists_t_with_rootRank normal offset hgp i (r + 1) hr).choose
  let S₁ := Finset.univ.filter (fun j : Fin n => j ≠ i ∧ lineRoot normal offset i j < t₁)
  let S₂ := Finset.univ.filter (fun j : Fin n => j ≠ i ∧ lineRoot normal offset i j < t₂)
  have ht12 : t₁ < t₂ := by
    by_contra hle; push Not at hle
    have hsub : S₂ ⊆ S₁ := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨_, hji, hlt⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, lt_of_lt_of_le hlt hle⟩
    have hcard := Finset.card_le_card hsub
    have hc1 : S₁.card = r := h1.2
    have hc2 : S₂.card = r + 1 := h2.2
    omega
  have hsub12 : S₁ ⊆ S₂ := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨_, hji, hlt⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, lt_trans hlt ht12⟩
  have hdiff_card : (S₂ \ S₁).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub12]
    have hc1 : S₁.card = r := h1.2
    have hc2 : S₂.card = r + 1 := h2.2
    omega
  obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have hj₀_mem : j₀ ∈ S₂ \ S₁ := by rw [hj₀_eq]; simp
  have hj₀_S2 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hj₀_mem).1
  have hj₀_notS1 := (Finset.mem_sdiff.mp hj₀_mem).2
  have hj₀_ne : j₀ ≠ i := hj₀_S2.2.1
  have hj₀_lt2 : lineRoot normal offset i j₀ < t₂ := hj₀_S2.2.2
  have hj₀_gt1 : t₁ < lineRoot normal offset i j₀ := by
    have hnot : ¬ (j₀ ≠ i ∧ lineRoot normal offset i j₀ < t₁) := by
      intro h; exact hj₀_notS1 (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, h⟩)
    have hle : t₁ ≤ lineRoot normal offset i j₀ := not_lt.mp (fun h => hnot ⟨hj₀_ne, h⟩)
    exact lt_of_le_of_ne hle (h1.1 j₀ hj₀_ne)
  refine ⟨j₀, hj₀_ne, ?_⟩
  intro σ
  ext k
  by_cases hki : k = i
  · subst hki
    simp [segChamber, lineChamber, flip_ne _ hj₀_ne.symm]
  · by_cases hkj : k = j₀
    · subst hkj
      simp only [segChamber, lineChamber, hki, flip_self, ↓reduceIte]
      rw [affineForm_linePt_other normal offset hgp (Ne.symm hki) t₁,
          affineForm_linePt_other normal offset hgp (Ne.symm hki) t₂]
      have hd := det2_ne_zero_of_gp normal offset hgp (Ne.symm hki)
      rcases lt_or_gt_of_ne hd with hdn | hdp
      · have hpos1 : 0 < det2 (normal i) (normal k) * (t₁ - lineRoot normal offset i k) :=
          mul_pos_of_neg_of_neg hdn (by linarith)
        have hneg2 : det2 (normal i) (normal k) * (t₂ - lineRoot normal offset i k) < 0 :=
          mul_neg_of_neg_of_pos hdn (by linarith)
        simp [hpos1, not_lt.mpr hneg2.le]
      · have hneg1 : det2 (normal i) (normal k) * (t₁ - lineRoot normal offset i k) < 0 :=
          mul_neg_of_pos_of_neg hdp (by linarith)
        have hpos2 : 0 < det2 (normal i) (normal k) * (t₂ - lineRoot normal offset i k) :=
          mul_pos hdp (by linarith)
        simp [not_lt.mpr hneg1.le, hpos2]
    · simp only [segChamber, lineChamber, hki, flip_ne _ hkj, ↓reduceIte, decide_eq_decide]
      rw [affineForm_linePt_other normal offset hgp (Ne.symm hki) t₁,
          affineForm_linePt_other normal offset hgp (Ne.symm hki) t₂]
      have hd := det2_ne_zero_of_gp normal offset hgp (Ne.symm hki)
      have hsame : lineRoot normal offset i k < t₁ ↔ lineRoot normal offset i k < t₂ := by
        constructor
        · intro h; exact lt_trans h ht12
        · intro h
          have hkS2 : k ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, h⟩
          by_contra hkNot
          have hkNotS1 : k ∉ S₁ := fun hm => hkNot (Finset.mem_filter.mp hm).2.2
          have hkDiff : k ∈ S₂ \ S₁ := Finset.mem_sdiff.mpr ⟨hkS2, hkNotS1⟩
          rw [hj₀_eq, Finset.mem_singleton] at hkDiff
          exact hkj hkDiff
      rcases lt_or_gt_of_ne hd with hdn | hdp
      · rw [mul_pos_iff_neg_left hdn, mul_pos_iff_neg_left hdn]
        constructor <;> intro h
        · by_contra h'; push Not at h'
          have := hsame.mp (lt_of_le_of_ne (by linarith) (h1.1 k hki).symm); linarith
        · by_contra h'; push Not at h'
          have := hsame.mpr (lt_of_le_of_ne (by linarith) (h2.1 k hki).symm); linarith
      · rw [mul_pos_iff_of_pos_left hdp, mul_pos_iff_of_pos_left hdp]
        simpa [sub_pos] using hsame.symm

/-! ### Section 3: Consecutive ranks, chamber count upper bound, and connectivity -/

private lemma rootRank_lineRoot_inj {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) (j : Fin n) {i₁ i₂ : Fin n}
    (h₁ : i₁ ≠ j) (h₂ : i₂ ≠ j)
    (heq : rootRank normal offset j (lineRoot normal offset j i₁) =
           rootRank normal offset j (lineRoot normal offset j i₂)) : i₁ = i₂ := by
  classical
  by_contra hne
  have hne_r : lineRoot normal offset j i₁ ≠ lineRoot normal offset j i₂ :=
    fun h => hne (lineRoot_inj normal offset hgp j h₁ h₂ h)
  rcases lt_or_gt_of_ne hne_r with hlt | hgt
  · let S₁ := Finset.univ.filter (fun k : Fin n => k ≠ j ∧ lineRoot normal offset j k < lineRoot normal offset j i₁)
    let S₂ := Finset.univ.filter (fun k : Fin n => k ≠ j ∧ lineRoot normal offset j k < lineRoot normal offset j i₂)
    have hsub : S₁ ⊂ S₂ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨_, hkj, hklt⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkj, lt_trans hklt hlt⟩
      · intro hSeq
        have hm2 : i₁ ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, h₁, hlt⟩
        rw [← hSeq] at hm2
        exact lt_irrefl _ (Finset.mem_filter.mp hm2).2.2
    have hlt_card := Finset.card_lt_card hsub
    exact hlt_card.ne heq
  · let S₁ := Finset.univ.filter (fun k : Fin n => k ≠ j ∧ lineRoot normal offset j k < lineRoot normal offset j i₁)
    let S₂ := Finset.univ.filter (fun k : Fin n => k ≠ j ∧ lineRoot normal offset j k < lineRoot normal offset j i₂)
    have hsub : S₂ ⊂ S₁ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨_, hkj, hklt⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkj, lt_trans hklt hgt⟩
      · intro hSeq
        have hm1 : i₂ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, h₂, hgt⟩
        rw [← hSeq] at hm1
        exact lt_irrefl _ (Finset.mem_filter.mp hm1).2.2
    have hlt_card := Finset.card_lt_card hsub
    exact hlt_card.ne heq.symm

private lemma segChamber_flip_ranks {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) {j i : Fin n} (hij : i ≠ j)
    {s₁ s₂ : Fin n} {σ₁ σ₂ : Bool}
    (hflip : segChamber normal offset hgp j s₂ σ₂ = flip (segChamber normal offset hgp j s₁ σ₁) i) :
    (s₁.val = rootRank normal offset j (lineRoot normal offset j i) ∧
     s₂.val = rootRank normal offset j (lineRoot normal offset j i) + 1) ∨
    (s₂.val = rootRank normal offset j (lineRoot normal offset j i) ∧
     s₁.val = rootRank normal offset j (lineRoot normal offset j i) + 1) := by
  classical
  have h1 := (exists_t_with_rootRank normal offset hgp j s₁.val s₁.isLt).choose_spec
  have h2 := (exists_t_with_rootRank normal offset hgp j s₂.val s₂.isLt).choose_spec
  set t₁ := (exists_t_with_rootRank normal offset hgp j s₁.val s₁.isLt).choose
  set t₂ := (exists_t_with_rootRank normal offset hgp j s₂.val s₂.isLt).choose
  let S₁ := Finset.univ.filter (fun k : Fin n => k ≠ j ∧ lineRoot normal offset j k < t₁)
  let S₂ := Finset.univ.filter (fun k : Fin n => k ≠ j ∧ lineRoot normal offset j k < t₂)
  let Sr := Finset.univ.filter (fun k : Fin n => k ≠ j ∧ lineRoot normal offset j k < lineRoot normal offset j i)
  have hdiff_i : lineRoot normal offset j i < t₁ ↔ ¬ (lineRoot normal offset j i < t₂) := by
    have hi_eq := congrArg (fun f => f i) hflip
    simp only [segChamber, lineChamber, hij, flip_self, ↓reduceIte] at hi_eq
    rw [affineForm_linePt_other normal offset hgp hij.symm t₁,
        affineForm_linePt_other normal offset hgp hij.symm t₂] at hi_eq
    have hd := det2_ne_zero_of_gp normal offset hgp hij.symm
    have hneq_b : (0 < det2 (normal j) (normal i) * (t₂ - lineRoot normal offset j i)) ↔
        ¬ (0 < det2 (normal j) (normal i) * (t₁ - lineRoot normal offset j i)) := by
      cases hdec : decide (0 < det2 (normal j) (normal i) * (t₁ - lineRoot normal offset j i))
      · rw [hdec] at hi_eq
        have h1' : ¬ (0 < det2 (normal j) (normal i) * (t₁ - lineRoot normal offset j i)) :=
          of_decide_eq_false hdec
        have h2' : 0 < det2 (normal j) (normal i) * (t₂ - lineRoot normal offset j i) :=
          of_decide_eq_true (by simpa using hi_eq)
        exact ⟨fun _ => h1', fun _ => h2'⟩
      · rw [hdec] at hi_eq
        have h1' : 0 < det2 (normal j) (normal i) * (t₁ - lineRoot normal offset j i) :=
          of_decide_eq_true hdec
        have h2' : ¬ (0 < det2 (normal j) (normal i) * (t₂ - lineRoot normal offset j i)) :=
          of_decide_eq_false (by simpa using hi_eq)
        exact ⟨fun h => absurd h h2', fun h => absurd h1' h⟩
    rcases lt_or_gt_of_ne hd with hdn | hdp
    · rw [mul_pos_iff_neg_left hdn, mul_pos_iff_neg_left hdn] at hneq_b
      constructor <;> intro h
      · intro h2lt; have h1' : ¬ (t₁ - lineRoot normal offset j i < 0) := by linarith
        have := hneq_b.mpr h1'; linarith
      · by_contra h1not
        have h1lt : t₁ - lineRoot normal offset j i < 0 := sub_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp h1not) (h1.1 i hij))
        have h2not : ¬ (t₂ - lineRoot normal offset j i < 0) := fun h2' => (hneq_b.mp h2') h1lt
        have h2gt : lineRoot normal offset j i < t₂ := lt_of_le_of_ne (by linarith) (Ne.symm (h2.1 i hij))
        exact h h2gt
    · rw [mul_pos_iff_of_pos_left hdp, mul_pos_iff_of_pos_left hdp] at hneq_b
      constructor <;> intro h
      · intro h2lt; exact (hneq_b.mp (sub_pos.mpr h2lt)) (sub_pos.mpr h)
      · by_contra h1not
        have h1le : ¬ (0 < t₁ - lineRoot normal offset j i) := by linarith
        exact h (sub_pos.mp (hneq_b.mpr h1le))
  have hsame_other : ∀ k : Fin n, k ≠ j → k ≠ i →
      (lineRoot normal offset j k < t₁ ↔ lineRoot normal offset j k < t₂) := by
    intro k hkj hki
    have hk_eq := congrArg (fun f => f k) hflip
    simp only [segChamber, lineChamber, hkj, flip_ne _ hki, ↓reduceIte, decide_eq_decide] at hk_eq
    rw [affineForm_linePt_other normal offset hgp hkj.symm t₁,
        affineForm_linePt_other normal offset hgp hkj.symm t₂] at hk_eq
    have hd := det2_ne_zero_of_gp normal offset hgp hkj.symm
    rcases lt_or_gt_of_ne hd with hdn | hdp
    · rw [mul_pos_iff_neg_left hdn, mul_pos_iff_neg_left hdn] at hk_eq
      constructor <;> intro h
      · by_contra h'; push Not at h'
        have h2lt : t₂ - lineRoot normal offset j k < 0 := sub_lt_zero.mpr (lt_of_le_of_ne h' (h2.1 k hkj))
        have := hk_eq.mp h2lt; linarith
      · by_contra h'; push Not at h'
        have h1lt : t₁ - lineRoot normal offset j k < 0 := sub_lt_zero.mpr (lt_of_le_of_ne h' (h1.1 k hkj))
        have := hk_eq.mpr h1lt; linarith
    · rw [mul_pos_iff_of_pos_left hdp, mul_pos_iff_of_pos_left hdp] at hk_eq
      simpa [sub_pos] using hk_eq.symm
  by_cases hi1 : lineRoot normal offset j i < t₁
  · right
    have hi2 : t₂ < lineRoot normal offset j i :=
      lt_of_le_of_ne (not_lt.mp (hdiff_i.mp hi1)) (h2.1 i hij)
    have hS2_eq : S₂ = Sr := by
      ext k
      simp only [S₂, Sr, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hkj : k = j
      · simp [hkj]
      · simp only [ne_eq, hkj, not_false_eq_true, true_and]
        by_cases hki : k = i
        · subst hki; have hnot : ¬ lineRoot normal offset j k < t₂ := by linarith
          simp [hnot]
        · constructor
          · intro h; exact lt_trans h hi2
          · intro h; exact (hsame_other k hkj hki).mp (lt_trans h hi1)
    have hS1_eq : S₁ = insert i Sr := by
      ext k
      simp only [S₁, Sr, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hki : k = i
      · subst hki; simp [hij, hi1]
      · simp only [hki, false_or]
        by_cases hkj : k = j
        · simp [hkj]
        · simp only [ne_eq, hkj, not_false_eq_true, true_and]
          rw [hsame_other k hkj hki]
          have hm : k ∈ S₂ ↔ k ∈ Sr := by rw [hS2_eq]
          simpa [S₂, Sr, hkj] using hm
    have hi_not : i ∉ Sr := by simp [Sr]
    have hc1 : s₁.val = S₁.card := h1.2.symm
    have hc2 : s₂.val = S₂.card := h2.2.symm
    rw [hS2_eq] at hc2
    rw [hS1_eq, Finset.card_insert_of_notMem hi_not] at hc1
    exact ⟨hc2, hc1⟩
  · left
    have hi1' : t₁ < lineRoot normal offset j i :=
      lt_of_le_of_ne (not_lt.mp hi1) (h1.1 i hij)
    have hi2 : lineRoot normal offset j i < t₂ := by
      by_contra h; exact hi1 (hdiff_i.mpr h)
    have hS1_eq : S₁ = Sr := by
      ext k
      simp only [S₁, Sr, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hkj : k = j
      · simp [hkj]
      · simp only [ne_eq, hkj, not_false_eq_true, true_and]
        by_cases hki : k = i
        · subst hki; have hnot : ¬ lineRoot normal offset j k < t₁ := by linarith
          simp [hnot]
        · constructor
          · intro h; exact lt_trans h hi1'
          · intro h; exact (hsame_other k hkj hki).mpr (lt_trans h hi2)
    have hS2_eq : S₂ = insert i Sr := by
      ext k
      simp only [S₂, Sr, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hki : k = i
      · subst hki; simp [hij, hi2]
      · simp only [hki, false_or]
        by_cases hkj : k = j
        · simp [hkj]
        · simp only [ne_eq, hkj, not_false_eq_true, true_and]
          rw [← hsame_other k hkj hki]
          have hm : k ∈ S₁ ↔ k ∈ Sr := by rw [hS1_eq]
          simpa [S₁, Sr, hkj] using hm
    have hi_not : i ∉ Sr := by simp [Sr]
    have hc1 : s₁.val = S₁.card := h1.2.symm
    have hc2 : s₂.val = S₂.card := h2.2.symm
    rw [hS1_eq] at hc1
    rw [hS2_eq, Finset.card_insert_of_notMem hi_not] at hc2
    exact ⟨hc1, hc2⟩

private lemma chambers_card_upper_bound :
    ∀ (n : ℕ) (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ),
      GeneralPosition normal offset →
      2 * (chambers normal offset).card ≤ 2 + n * (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro normal offset _
    have hle : (chambers normal offset).card ≤ Fintype.card (Fin 0 → Bool) :=
      Finset.card_le_univ _
    simp at hle
    omega
  | succ m ih =>
    intro normal offset hgp
    classical
    let z : Fin (m + 1) := Fin.last m
    let emb : Fin m ↪ Fin (m + 1) := ⟨z.succAbove, z.succAbove_right_injective⟩
    have hgp' := gp_comp_emb normal offset hgp emb
    have hih := ih (normal ∘ emb) (offset ∘ emb) hgp'
    let C := chambers normal offset
    let C' := chambers (normal ∘ emb) (offset ∘ emb)
    let proj : (Fin (m + 1) → Bool) → (Fin m → Bool) := fun s => s ∘ emb
    have hproj_mem : ∀ s ∈ C, proj s ∈ C' := by
      intro s hs
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hs).2
      unfold C' chambers
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, x, fun k => hx (emb k)⟩
    -- Split C into C_single (where flip s z ∉ C) and C_both (where flip s z ∈ C)
    -- Better: partition C into C_true (s z = true) and C_false (s z = false)?
    -- No: for each c' ∈ C', fiber size is 1 or 2; fiber size is 2 iff both lifts are in C!
    -- Even simpler: C = (C.filter (fun s => flip s z ∉ C)) ∪ (C.filter (fun s => flip s z ∈ C ∧ s z = true))
    -- ∪ (C.filter (fun s => flip s z ∈ C ∧ s z = false))!
    let A₁ := C.filter (fun s => s z = true ∧ flip s z ∈ C)
    let A₂ := C.filter (fun s => s ∉ A₁)
    have hC_card : C.card = A₁.card + A₂.card := by
      have hsub : A₁ ⊆ C := Finset.filter_subset _ _
      have hA2 : A₂ = C \ A₁ := by ext s; simp [A₂]
      rw [hA2, Finset.card_sdiff_of_subset hsub]
      have := Finset.card_le_card hsub
      omega
    have hA1_le : A₁.card ≤ m + 1 := by
      have hsub : A₁ ⊆ Finset.univ.image (fun r : Fin (m + 1) => segChamber normal offset hgp z r true) := by
        intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hsC, hsz, hfsC⟩
        obtain ⟨r, hr⟩ := exists_segChamber_of_adj normal offset hgp hsC hfsC
        rw [hsz] at hr
        exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩
      calc A₁.card ≤ (Finset.univ.image (fun r : Fin (m + 1) => segChamber normal offset hgp z r true)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_image_le
        _ = m + 1 := by simp
    have hA2_le : A₂.card ≤ C'.card := by
      have hinj : Set.InjOn proj (A₂ : Set (Fin (m + 1) → Bool)) := by
        intro s₁ hs₁ s₂ hs₂ hpeq
        rcases Finset.mem_filter.mp hs₁ with ⟨hs1C, hs1not⟩
        rcases Finset.mem_filter.mp hs₂ with ⟨hs2C, hs2not⟩
        by_cases hz_eq : s₁ z = s₂ z
        · ext k
          by_cases hkz : k = z
          · subst hkz; exact hz_eq
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkz
            exact congrFun hpeq j
        · exfalso
          have hflip : s₂ = flip s₁ z := by
            ext k
            by_cases hkz : k = z
            · subst hkz; simp only [flip_self]
              cases h1 : s₁ z <;> cases h2 : s₂ z <;> simp_all
            · rw [flip_ne _ hkz]
              obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkz
              exact (congrFun hpeq j).symm
          cases h1 : s₁ z
          · have h2 : s₂ z = true := by cases h2 : s₂ z <;> simp_all
            have hfs2 : flip s₂ z ∈ C := by rw [hflip, flip_flip]; exact hs1C
            exact hs2not (Finset.mem_filter.mpr ⟨hs2C, h2, hfs2⟩)
          · have hfs1 : flip s₁ z ∈ C := hflip ▸ hs2C
            exact hs1not (Finset.mem_filter.mpr ⟨hs1C, h1, hfs1⟩)
      calc A₂.card = (A₂.image proj).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ C'.card := Finset.card_le_card (fun c' hc' => by
            rcases Finset.mem_image.mp hc' with ⟨s, hs, rfl⟩
            exact hproj_mem s (Finset.mem_filter.mp hs).1)
    have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    dsimp only [C, C'] at hC_card hA2_le
    omega

private lemma split_chambers_card_ge {m : ℕ} (normal : Fin (m + 1) → Fin 2 → ℝ)
    (offset : Fin (m + 1) → ℝ) (hgp : GeneralPosition normal offset) (z : Fin (m + 1)) :
    let emb : Fin m ↪ Fin (m + 1) := ⟨z.succAbove, z.succAbove_right_injective⟩
    let C := chambers normal offset
    let C' := chambers (normal ∘ emb) (offset ∘ emb)
    let L := C'.filter (fun c' => ∃ s ∈ C, s ∘ emb = c' ∧ flip s z ∈ C)
    m + 1 ≤ L.card := by
  intro emb C C' L
  classical
  let f : Fin (m + 1) → (Fin m → Bool) := fun r => segChamber normal offset hgp z r true ∘ emb
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ h
    apply segChamber_inj_rank normal offset hgp z (σ₁ := true) (σ₂ := true)
    intro j hjz
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hjz
    exact congrFun h k
  have hsub : Finset.univ.image f ⊆ L := by
    intro c' hc'
    rcases Finset.mem_image.mp hc' with ⟨r, _, rfl⟩
    have hmem : segChamber normal offset hgp z r true ∈ C := segChamber_mem normal offset hgp z r true
    have hmem' : f r ∈ C' := by
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hmem).2
      unfold C' chambers
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, x, fun k => hx (emb k)⟩
    have hflip : flip (segChamber normal offset hgp z r true) z ∈ C := by
      rw [flip_segChamber_self]; exact segChamber_mem normal offset hgp z r false
    exact Finset.mem_filter.mpr ⟨hmem', segChamber normal offset hgp z r true, hmem, rfl, hflip⟩
  calc m + 1 = (Finset.univ : Finset (Fin (m + 1))).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ L.card := Finset.card_le_card hsub

private lemma boundaryCard_compl {n : ℕ} (C S : Finset (Fin n → Bool)) (hsub : S ⊆ C) :
    boundaryCard C (C \ S) = boundaryCard C S := by
  classical
  unfold boundaryCard
  have hCs : C \ (C \ S) = S := Finset.sdiff_sdiff_eq_self hsub
  rw [hCs]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, huniq⟩
    rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, ?_⟩
    rcases huniq with ⟨i, hi, hu⟩
    exact ⟨i, hi.symm, fun j hj => hu j hj.symm⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, huniq⟩
    rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
    refine ⟨(p.2, p.1), ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, ?_⟩
    rcases huniq with ⟨i, hi, hu⟩
    exact ⟨i, hi.symm, fun j hj => hu j hj.symm⟩

private lemma exists_avoiding_finset_Ioo (S : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ t : ℝ, a < t ∧ t < b ∧ t ∉ S := by
  have hinf : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  have hne : (Set.Ioo a b \ (S : Set ℝ)).Nonempty := (hinf.sdiff S.finite_toSet).nonempty
  rcases hne with ⟨t, ⟨ha, hb⟩, htS⟩
  exact ⟨t, ha, hb, htS⟩

private lemma boundaryCard_pos_of_nonempty_proper {n : ℕ} (normal : Fin n → Fin 2 → ℝ)
    (offset : Fin n → ℝ) (hgp : GeneralPosition normal offset)
    (S : Finset (Fin n → Bool)) (hsub : S ⊆ chambers normal offset)
    (hne : S.Nonempty) (hrem : (chambers normal offset \ S).Nonempty) :
    1 ≤ boundaryCard (chambers normal offset) S := by
  classical
  obtain ⟨u, huS⟩ := hne
  obtain ⟨v, hvRem⟩ := hrem
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (hsub huS)).2
  obtain ⟨y, hy⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hvRem).1).2
  -- Choose dir = (1, m) so that dot2 (normal i) dir ≠ 0 for all i, and det2 dir (interPt i j - x) ≠ 0 for all i ≠ j
  let badM1 : Finset ℝ := Finset.univ.image (fun i : Fin n => -(normal i 0) / (normal i 1))
  let badM2 : Finset ℝ :=
    (Finset.univ ×ˢ Finset.univ).image (fun p : Fin n × Fin n =>
      (interPt normal offset p.1 p.2 1 - x 1) / (interPt normal offset p.1 p.2 0 - x 0))
  obtain ⟨m, _, _, hm_not⟩ := exists_avoiding_finset_Ioo (badM1 ∪ badM2) (show (0 : ℝ) < 1 by norm_num)
  let dir : Fin 2 → ℝ := fun k => if k = 0 then 1 else m
  have hdir_norm : ∀ i : Fin n, dot2 (normal i) dir ≠ 0 := by
    intro i h0
    have hdot : normal i 0 + normal i 1 * m = 0 := by
      simp only [dot2, dir, Fin.isValue, ↓reduceIte, one_ne_zero] at h0; linarith
    by_cases hi1 : normal i 1 = 0
    · have hi0 : normal i 0 = 0 := by rw [hi1] at hdot; linarith
      have hns := normSq_pos_of_gp normal offset hgp i
      unfold normSq at hns; rw [hi0, hi1] at hns; norm_num at hns
    · have hmeq : m = -(normal i 0) / (normal i 1) := by field_simp [hi1]; linarith
      exact hm_not (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hmeq.symm⟩))
  have hdir_inter : ∀ i j : Fin n, i ≠ j → det2 dir (interPt normal offset i j - x) ≠ 0 := by
    intro i j hij h0
    have hdet : (interPt normal offset i j 1 - x 1) - m * (interPt normal offset i j 0 - x 0) = 0 := by
      simp only [det2, dir, Pi.sub_apply, Fin.isValue, ↓reduceIte, one_ne_zero] at h0; linarith
    by_cases hx0 : interPt normal offset i j 0 - x 0 = 0
    · have hx1 : interPt normal offset i j 1 - x 1 = 0 := by rw [hx0] at hdet; linarith
      have hpx : interPt normal offset i j = x := by
        ext k; fin_cases k <;> simp [sub_eq_zero.mp hx0, sub_eq_zero.mp hx1]
      have hxi := hx i
      have h0i : affineForm normal offset i x = 0 := by
        rw [← hpx]; exact affineForm_interPt_left normal offset hgp hij
      cases hui : u i <;> simp [hui, h0i] at hxi
    · have hmeq : m = (interPt normal offset i j 1 - x 1) / (interPt normal offset i j 0 - x 0) := by
        field_simp [hx0]; linarith
      exact hm_not (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hmeq.symm⟩))
  -- Choose ε > 0 so y + t • dir witnesses v for all t ∈ (0, ε)
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ i : Fin n,
      ε * |dot2 (normal i) dir| < |affineForm normal offset i y| := by
    by_cases hn : (Finset.univ : Finset (Fin n)).Nonempty
    · let bound : Fin n → ℝ := fun i =>
        |affineForm normal offset i y| / (|dot2 (normal i) dir| + 1)
      obtain ⟨i₀, hi₀, hi₀_min⟩ := Finset.exists_min_image Finset.univ bound hn
      have hne0 : affineForm normal offset i₀ y ≠ 0 := by
        have hyi := hy i₀; cases hvi : v i₀ <;> simp [hvi] at hyi <;> linarith
      have hpos : 0 < bound i₀ := div_pos (abs_pos.mpr hne0) (by positivity)
      refine ⟨bound i₀, hpos, ?_⟩
      intro i
      have hle := hi₀_min i (Finset.mem_univ i)
      have hden : 0 < |dot2 (normal i) dir| + 1 := by positivity
      have h1 : bound i₀ * (|dot2 (normal i) dir| + 1) ≤ |affineForm normal offset i y| := by
        calc bound i₀ * (|dot2 (normal i) dir| + 1)
            ≤ bound i * (|dot2 (normal i) dir| + 1) := mul_le_mul_of_nonneg_right hle hden.le
          _ = |affineForm normal offset i y| := by dsimp only [bound]; field_simp [hden.ne']
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hn
      exact ⟨1, zero_lt_one, fun i => by exfalso; exact Finset.notMem_empty i (hn ▸ Finset.mem_univ i)⟩
  obtain ⟨ε, hε_pos, hε_lt⟩ := hε_ex
  -- Avoid finitely many t making dot2 (normal i) (y' - x) = 0 or det2 (y' - x) (interPt i j - x) = 0
  let badT1 : Finset ℝ := Finset.univ.image (fun i : Fin n =>
    -(dot2 (normal i) (y - x)) / dot2 (normal i) dir)
  let badT2 : Finset ℝ := (Finset.univ ×ˢ Finset.univ).image (fun p : Fin n × Fin n =>
    -(det2 (y - x) (interPt normal offset p.1 p.2 - x)) /
      det2 dir (interPt normal offset p.1 p.2 - x))
  obtain ⟨t, ht0, htε, ht_not⟩ := exists_avoiding_finset_Ioo (badT1 ∪ badT2) hε_pos
  let y' : Fin 2 → ℝ := y + t • dir
  have hy' : ∀ i : Fin n, if v i then 0 < affineForm normal offset i y'
      else affineForm normal offset i y' < 0 := by
    intro i
    have haff : affineForm normal offset i y' =
        affineForm normal offset i y + t * dot2 (normal i) dir := by
      simp only [y', affineForm_eq_dot2, dot2_add_right, dot2_smul_right]; ring
    rw [haff]
    have hlt : |t * dot2 (normal i) dir| < |affineForm normal offset i y| := by
      rw [abs_mul, abs_of_pos ht0]
      have := hε_lt i
      nlinarith [abs_nonneg (dot2 (normal i) dir)]
    have hyi := hy i
    cases hvi : v i <;> simp only [hvi, Bool.false_eq_true, ↓reduceIte] at hyi ⊢
    · rw [abs_of_neg hyi] at hlt; linarith [(abs_lt.mp hlt).2]
    · rw [abs_of_pos hyi] at hlt; linarith [(abs_lt.mp hlt).1]
  have hslope_ne : ∀ i : Fin n, dot2 (normal i) (y' - x) ≠ 0 := by
    intro i h0
    have hd := hdir_norm i
    have heq : dot2 (normal i) (y - x) + t * dot2 (normal i) dir = 0 := by
      have : y' - x = (y - x) + t • dir := by ext k; simp [y']; ring
      rw [this, dot2_add_right, dot2_smul_right] at h0; exact h0
    have hteq : t = -(dot2 (normal i) (y - x)) / dot2 (normal i) dir := by
      field_simp [hd]; linarith
    exact ht_not (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hteq.symm⟩))
  -- Now along γ(s) = x + s • (y' - x), each line i has a unique root r i, and all r i are distinct!
  let r : Fin n → ℝ := fun i => -(affineForm normal offset i x) / dot2 (normal i) (y' - x)
  have haff_gamma : ∀ (i : Fin n) (s : ℝ),
      affineForm normal offset i (x + s • (y' - x)) = dot2 (normal i) (y' - x) * (s - r i) := by
    intro i s
    have hs := hslope_ne i
    simp only [r, affineForm_eq_dot2, dot2_add_right, dot2_smul_right]
    field_simp [hs]; ring
  have hr_inj : Function.Injective r := by
    intro i j hij
    by_contra hne
    let z : Fin 2 → ℝ := x + r i • (y' - x)
    have hzi : affineForm normal offset i z = 0 := by rw [haff_gamma]; ring
    have hzj : affineForm normal offset j z = 0 := by rw [haff_gamma, hij]; ring
    have hz_eq : z = interPt normal offset i j := by
      have hd := det2_ne_zero_of_gp normal offset hgp hne
      rw [affineForm_eq_dot2] at hzi hzj
      unfold dot2 at hzi hzj
      ext k
      fin_cases k
      · show z 0 = (offset i * normal j 1 - offset j * normal i 1) / det2 (normal i) (normal j)
        field_simp [hd]; unfold det2; linear_combination normal j 1 * hzi - normal i 1 * hzj
      · show z 1 = (normal i 0 * offset j - normal j 0 * offset i) / det2 (normal i) (normal j)
        field_simp [hd]; unfold det2; linear_combination -normal j 0 * hzi + normal i 0 * hzj
    have hdet0 : det2 (y' - x) (interPt normal offset i j - x) = 0 := by
      rw [← hz_eq]
      have : z - x = r i • (y' - x) := by ext k; simp [z]
      rw [this]
      simp only [det2, Pi.smul_apply, smul_eq_mul]; ring
    have hdet_exp : det2 (y - x) (interPt normal offset i j - x) +
        t * det2 dir (interPt normal offset i j - x) = 0 := by
      have : y' - x = (y - x) + t • dir := by ext k; simp [y']; ring
      rw [this] at hdet0
      simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdet0 ⊢
      linarith
    have hdi := hdir_inter i j hne
    have hteq : t = -(det2 (y - x) (interPt normal offset i j - x)) /
        det2 dir (interPt normal offset i j - x) := by
      field_simp [hdi]; linarith
    exact ht_not (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hteq.symm⟩))
  -- Now sort the roots in (0, 1) and step across them from s = 0 (u ∈ S) to s = 1 (v ∈ C \ S)!
  let B : Finset (Fin n) := Finset.univ.filter (fun i => 0 < r i ∧ r i < 1)
  let R : Finset ℝ := B.image r
  let mB := R.card
  let emb : Fin mB ↪o ℝ := R.orderEmbOfFin rfl
  let pts : Fin (mB + 1) → ℝ := fun k =>
    if hk0 : k.val = 0 then 0
    else if hkt : k.val = mB then 1
    else (emb ⟨k.val - 1, by omega⟩ + emb ⟨k.val, by omega⟩) / 2
  have hpts_av : ∀ (k : Fin (mB + 1)) (i : Fin n), pts k ≠ r i := by
    intro k i heq
    have hrange : ∀ a, a ∈ R ↔ ∃ q : Fin mB, emb q = a := by
      intro a
      constructor
      · intro ha
        have ha' : a ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin R rfl]; exact ha
        exact ha'
      · rintro ⟨q, rfl⟩; exact Finset.orderEmbOfFin_mem R rfl q
    dsimp only [pts] at heq
    split_ifs at heq with hk0 hkt
    · have h0 : affineForm normal offset i x = 0 := by
        have := haff_gamma i 0; simp at this; rw [this, ← heq]; ring
      have hxi := hx i; cases hui : u i <;> simp [hui, h0] at hxi
    · have h1 : affineForm normal offset i y' = 0 := by
        have := haff_gamma i 1
        have hxy : x + (1 : ℝ) • (y' - x) = y' := by ext q; simp
        rw [hxy] at this; rw [this, ← heq]; ring
      have hyi := hy' i; cases hvi : v i <;> simp [hvi, h1] at hyi
    · have hmem : r i ∈ R := by
        apply Finset.mem_image_of_mem
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ i, ?_, ?_⟩
        · have hm0 : emb ⟨k.val - 1, by omega⟩ ∈ R := Finset.orderEmbOfFin_mem R rfl _
          have hm1 : emb ⟨k.val, by omega⟩ ∈ R := Finset.orderEmbOfFin_mem R rfl _
          rcases Finset.mem_image.mp hm0 with ⟨i₀, hi₀, hi₀e⟩
          rcases Finset.mem_image.mp hm1 with ⟨i₁, hi₁, hi₁e⟩
          linarith [(Finset.mem_filter.mp hi₀).2.1, (Finset.mem_filter.mp hi₁).2.1]
        · have hm0 : emb ⟨k.val - 1, by omega⟩ ∈ R := Finset.orderEmbOfFin_mem R rfl _
          have hm1 : emb ⟨k.val, by omega⟩ ∈ R := Finset.orderEmbOfFin_mem R rfl _
          rcases Finset.mem_image.mp hm0 with ⟨i₀, hi₀, hi₀e⟩
          rcases Finset.mem_image.mp hm1 with ⟨i₁, hi₁, hi₁e⟩
          linarith [(Finset.mem_filter.mp hi₀).2.2, (Finset.mem_filter.mp hi₁).2.2]
      rcases (hrange _).mp hmem with ⟨q, hq⟩
      have hlt_mid : emb ⟨k.val - 1, by omega⟩ < emb ⟨k.val, by omega⟩ :=
        emb.strictMono (by show k.val - 1 < k.val; omega)
      by_cases hqk : q.val < k.val
      · have hle : emb q ≤ emb ⟨k.val - 1, by omega⟩ := emb.monotone (by show q.val ≤ k.val - 1; omega)
        linarith
      · have hge : emb ⟨k.val, by omega⟩ ≤ emb q := emb.monotone (by show k.val ≤ q.val; omega)
        linarith
  let ch : Fin (mB + 1) → (Fin n → Bool) := fun k i =>
    decide (0 < affineForm normal offset i (x + pts k • (y' - x)))
  have hch_mem : ∀ k : Fin (mB + 1), ch k ∈ chambers normal offset := by
    intro k
    unfold chambers; rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, x + pts k • (y' - x), ?_⟩
    intro i
    have hne0 : affineForm normal offset i (x + pts k • (y' - x)) ≠ 0 := by
      rw [haff_gamma]; exact mul_ne_zero (hslope_ne i) (sub_ne_zero.mpr (hpts_av k i))
    dsimp only [ch]
    split_ifs with hpos
    · exact of_decide_eq_true hpos
    · exact lt_of_le_of_ne (not_lt.mp (by simpa using hpos)) hne0
  have hch0 : ch ⟨0, Nat.zero_lt_succ mB⟩ = u := by
    ext i
    simp only [ch, pts, ↓reduceDIte, zero_smul, add_zero]
    have hxi := hx i
    cases hui : u i <;> simp [hui] at hxi ⊢
    · exact hxi.le
    · exact hxi
  have hchLast : ch ⟨mB, Nat.lt_succ_self mB⟩ = v := by
    ext i
    have hxy : x + (1 : ℝ) • (y' - x) = y' := by ext q; simp
    by_cases hm0 : mB = 0
    · -- Wait: if mB = 0, then 0 < r i < 1 is empty, so x and y' have same signs, contradicting u ≠ v!
      exfalso
      have hB0 : B = ∅ := by
        by_contra hBne
        have hpos : 0 < R.card := Finset.card_pos.mpr ((Finset.nonempty_iff_ne_empty.mpr hBne).image r)
        omega
      have hueqv : u = v := by
        ext j
        have hno : ¬ (0 < r j ∧ r j < 1) := by
          intro h; exact Finset.notMem_empty j (hB0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        have h0ne : (0 : ℝ) ≠ r j := by
          intro h; have h0 := haff_gamma j 0; simp at h0; rw [← h] at h0
          have hxj := hx j; cases huj : u j <;> simp [huj] at hxj <;> linarith
        have h1ne : (1 : ℝ) ≠ r j := by
          intro h; have h1 := haff_gamma j 1; rw [hxy, ← h] at h1
          have hyj := hy' j; cases hvj : v j <;> simp [hvj] at hyj <;> linarith
        have hsame : 0 < (0 - r j) * (1 - r j) := by
          rcases not_and_or.mp hno with hle | hge
          · have hlt : r j < 0 := lt_of_le_of_ne (not_lt.mp hle) h0ne.symm
            exact mul_pos (by linarith) (by linarith)
          · have hgt : 1 < r j := lt_of_le_of_ne (not_lt.mp hge) h1ne
            exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        have ha0 : affineForm normal offset j x = dot2 (normal j) (y' - x) * (0 - r j) := by
          simpa using haff_gamma j 0
        have ha1 : affineForm normal offset j y' = dot2 (normal j) (y' - x) * (1 - r j) := by
          simpa [hxy] using haff_gamma j 1
        have hprod : 0 < affineForm normal offset j x * affineForm normal offset j y' := by
          rw [ha0, ha1]
          have : (dot2 (normal j) (y' - x) * (0 - r j)) * (dot2 (normal j) (y' - x) * (1 - r j)) =
              dot2 (normal j) (y' - x) ^ 2 * ((0 - r j) * (1 - r j)) := by ring
          rw [this]
          exact mul_pos (sq_pos_of_ne_zero (hslope_ne j)) hsame
        have hxj := hx j; have hyj := hy' j
        cases huj : u j <;> cases hvj : v j <;> simp [huj, hvj] at hxj hyj ⊢
        · linarith [mul_neg_of_neg_of_pos hxj hyj]
        · linarith [mul_neg_of_pos_of_neg hxj hyj]
      exact (Finset.mem_sdiff.mp hvRem).2 (hueqv ▸ huS)
    · simp only [ch, pts, hm0, ↓reduceDIte, hxy]
      have hyi := hy' i
      cases hvi : v i <;> simp [hvi] at hyi ⊢
      · exact hyi.le
      · exact hyi
  -- Discrete IVT on k ∈ Fin (mB + 1): find k < mB with ch k ∈ S and ch (k+1) ∉ S!
  have hstep : ∃ k : ℕ, ∃ hk : k + 1 < mB + 1,
      ch ⟨k, by omega⟩ ∈ S ∧ ch ⟨k + 1, hk⟩ ∉ S := by
    by_contra hall; push Not at hall
    have hind : ∀ k : ℕ, (hk : k < mB + 1) → ch ⟨k, hk⟩ ∈ S := by
      intro k
      induction k with
      | zero => intro _; rw [hch0]; exact huS
      | succ k ih => intro hk; exact hall k hk (ih (by omega))
    exact (Finset.mem_sdiff.mp hvRem).2 (hchLast ▸ hind mB (Nat.lt_succ_self mB))
  obtain ⟨k, hk, hch_in, hch_out⟩ := hstep
  -- Between pts k and pts (k+1), the ONLY root is emb k = r i₀!
  have hm0 : emb ⟨k, by omega⟩ ∈ R := Finset.orderEmbOfFin_mem R rfl ⟨k, by omega⟩
  rcases Finset.mem_image.mp hm0 with ⟨i₀, hi₀B, hi₀_eq⟩
  have hpts_lt : pts ⟨k, by omega⟩ < r i₀ ∧ r i₀ < pts ⟨k + 1, hk⟩ := by
    have hi₀_bnd := (Finset.mem_filter.mp hi₀B).2
    constructor
    · dsimp only [pts]
      split_ifs with h1 h2
      · exact hi₀_bnd.1
      · omega
      · have hlt : emb ⟨k - 1, by omega⟩ < emb ⟨k, by omega⟩ :=
          emb.strictMono (by show k - 1 < k; omega)
        linarith
    · have hk1_ne0 : (⟨k + 1, hk⟩ : Fin (mB + 1)).val ≠ 0 := Nat.succ_ne_zero k
      simp only [pts, hk1_ne0, ↓reduceDIte]
      split_ifs with h2
      · exact hi₀_bnd.2
      · have hsub1 : (⟨k + 1 - 1, by omega⟩ : Fin mB) = ⟨k, by omega⟩ := Fin.ext (by simp)
        rw [hsub1]
        have hlt : emb ⟨k, by omega⟩ < emb ⟨k + 1, by omega⟩ :=
          emb.strictMono (by show k < k + 1; omega)
        linarith
  have hflip : ch ⟨k + 1, hk⟩ = flip (ch ⟨k, by omega⟩) i₀ := by
    ext j
    by_cases hji : j = i₀
    · subst hji
      simp only [ch, flip_self]
      rw [haff_gamma, haff_gamma]
      have hs := hslope_ne j
      rcases lt_or_gt_of_ne hs with hsn | hsp
      · have h1 : 0 < dot2 (normal j) (y' - x) * (pts ⟨k, by omega⟩ - r j) :=
          mul_pos_of_neg_of_neg hsn (by linarith)
        have h2 : dot2 (normal j) (y' - x) * (pts ⟨k + 1, hk⟩ - r j) < 0 :=
          mul_neg_of_neg_of_pos hsn (by linarith)
        simp [h1, not_lt.mpr h2.le]
      · have h1 : dot2 (normal j) (y' - x) * (pts ⟨k, by omega⟩ - r j) < 0 :=
          mul_neg_of_pos_of_neg hsp (by linarith)
        have h2 : 0 < dot2 (normal j) (y' - x) * (pts ⟨k + 1, hk⟩ - r j) :=
          mul_pos hsp (by linarith)
        simp [not_lt.mpr h1.le, h2]
    · simp only [ch, flip_ne _ hji, decide_eq_decide]
      rw [haff_gamma, haff_gamma]
      have hsame_side : 0 < (pts ⟨k, by omega⟩ - r j) * (pts ⟨k + 1, hk⟩ - r j) := by
        have hnot_between : ¬ (pts ⟨k, by omega⟩ < r j ∧ r j < pts ⟨k + 1, hk⟩) := by
          rintro ⟨hlt1, hlt2⟩
          have hjB : j ∈ B := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ j, ?_, ?_⟩
            · have h0le : 0 ≤ pts ⟨k, by omega⟩ := by
                dsimp only [pts]; split_ifs
                · exact le_rfl
                · exact zero_le_one
                · have hm1 := Finset.orderEmbOfFin_mem R rfl ⟨k - 1, by omega⟩
                  have hm2 := Finset.orderEmbOfFin_mem R rfl ⟨k, by omega⟩
                  rcases Finset.mem_image.mp hm1 with ⟨a, ha, hae⟩
                  rcases Finset.mem_image.mp hm2 with ⟨b, hb, hbe⟩
                  linarith [(Finset.mem_filter.mp ha).2.1, (Finset.mem_filter.mp hb).2.1]
              linarith
            · have hle1 : pts ⟨k + 1, hk⟩ ≤ 1 := by
                have hk1_ne0 : (⟨k + 1, hk⟩ : Fin (mB + 1)).val ≠ 0 := Nat.succ_ne_zero k
                simp only [pts, hk1_ne0, ↓reduceDIte]
                split_ifs
                · exact le_rfl
                · have hsub1 : (⟨k + 1 - 1, by omega⟩ : Fin mB) = ⟨k, by omega⟩ := Fin.ext (by simp)
                  rw [hsub1]
                  have hm1 := Finset.orderEmbOfFin_mem R rfl ⟨k, by omega⟩
                  have hm2 := Finset.orderEmbOfFin_mem R rfl ⟨k + 1, by omega⟩
                  rcases Finset.mem_image.mp hm1 with ⟨a, ha, hae⟩
                  rcases Finset.mem_image.mp hm2 with ⟨b, hb, hbe⟩
                  linarith [(Finset.mem_filter.mp ha).2.2, (Finset.mem_filter.mp hb).2.2]
              linarith
          have hjR : r j ∈ R := Finset.mem_image_of_mem r hjB
          have hrange := Finset.range_orderEmbOfFin R rfl
          have hj_rng : r j ∈ Set.range emb := by rw [hrange]; exact hjR
          rcases hj_rng with ⟨q, hq⟩
          have hq_ne : q.val ≠ k := by
            intro hqk
            have hqeq : q = ⟨k, by omega⟩ := Fin.ext hqk
            rw [hqeq, ← hi₀_eq] at hq
            exact hji (hr_inj hq.symm)
          by_cases hqlt : q.val < k
          · have hle : emb q ≤ emb ⟨k - 1, by omega⟩ := emb.monotone (by show q.val ≤ k - 1; omega)
            have hlt_emb : emb ⟨k - 1, by omega⟩ < emb ⟨k, by omega⟩ :=
              emb.strictMono (by show k - 1 < k; omega)
            dsimp only [pts] at hlt1
            split_ifs at hlt1 with h1 h2
            · omega
            · omega
            · linarith
          · have hqlt' : q.val < mB := q.isLt
            have hqge : k + 1 ≤ q.val := by omega
            have hk1_ne0 : (⟨k + 1, hk⟩ : Fin (mB + 1)).val ≠ 0 := Nat.succ_ne_zero k
            simp only [pts, hk1_ne0, ↓reduceDIte] at hlt2
            split_ifs at hlt2 with h2
            · omega
            · have hge : emb ⟨k + 1, by omega⟩ ≤ emb q := emb.monotone hqge
              have hlt_emb : emb ⟨k, by omega⟩ < emb ⟨k + 1, by omega⟩ :=
                emb.strictMono (by show k < k + 1; omega)
              have hsub1 : (⟨k + 1 - 1, by omega⟩ : Fin mB) = ⟨k, by omega⟩ := Fin.ext (by simp)
              rw [hsub1] at hlt2
              linarith
        have hne1 := hpts_av ⟨k, by omega⟩ j
        have hne2 := hpts_av ⟨k + 1, hk⟩ j
        rcases not_and_or.mp hnot_between with hle | hge
        · have h1 : r j < pts ⟨k, by omega⟩ := lt_of_le_of_ne (not_lt.mp hle) hne1.symm
          exact mul_pos (by linarith) (by linarith)
        · have h2 : pts ⟨k + 1, hk⟩ < r j := lt_of_le_of_ne (not_lt.mp hge) hne2
          exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have hprod : 0 < (dot2 (normal j) (y' - x) * (pts ⟨k, by omega⟩ - r j)) *
          (dot2 (normal j) (y' - x) * (pts ⟨k + 1, hk⟩ - r j)) := by
        have : (dot2 (normal j) (y' - x) * (pts ⟨k, by omega⟩ - r j)) *
            (dot2 (normal j) (y' - x) * (pts ⟨k + 1, hk⟩ - r j)) =
            dot2 (normal j) (y' - x) ^ 2 * ((pts ⟨k, by omega⟩ - r j) * (pts ⟨k + 1, hk⟩ - r j)) := by ring
        rw [this]
        exact mul_pos (sq_pos_of_ne_zero (hslope_ne j)) hsame_side
      constructor <;> intro h
      · by_contra h'; push Not at h'
        have hneg : dot2 (normal j) (y' - x) * (pts ⟨k, by omega⟩ - r j) < 0 :=
          lt_of_le_of_ne h' (mul_ne_zero (hslope_ne j) (sub_ne_zero.mpr (hpts_av ⟨k, by omega⟩ j)))
        linarith [mul_neg_of_neg_of_pos hneg h]
      · by_contra h'; push Not at h'
        have hneg : dot2 (normal j) (y' - x) * (pts ⟨k + 1, hk⟩ - r j) < 0 :=
          lt_of_le_of_ne h' (mul_ne_zero (hslope_ne j) (sub_ne_zero.mpr (hpts_av ⟨k + 1, hk⟩ j)))
        linarith [mul_neg_of_pos_of_neg h hneg]
  unfold boundaryCard
  apply Finset.card_pos.mpr
  refine ⟨(ch ⟨k, by omega⟩, ch ⟨k + 1, hk⟩), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨hch_in, Finset.mem_sdiff.mpr ⟨hch_mem ⟨k + 1, hk⟩, hch_out⟩⟩, ?_⟩⟩
  exact (existsUnique_diff_iff_exists_flip _ _).mpr ⟨i₀, hflip⟩

/-! ### Section 4: Connected-component bound and main theorem -/

private def adjIn {n : ℕ} (K : Finset (Fin n → Bool)) (u v : Fin n → Bool) : Prop :=
  u ∈ K ∧ v ∈ K ∧ ∃ i : Fin n, v = flip u i

private def IsConnected {n : ℕ} (K : Finset (Fin n → Bool)) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, Relation.ReflTransGen (adjIn K) u v

private def NoFullLine {n : ℕ} (C K : Finset (Fin n → Bool)) : Prop :=
  ∀ i : Fin n, ∃ c ∈ C, flip c i ∈ C ∧ c ∉ K

private noncomputable def lineBoundaryCard {n : ℕ} (C K : Finset (Fin n → Bool)) (i : Fin n) : ℕ := by
  classical
  exact (K.filter (fun u => flip u i ∈ C \ K)).card

private lemma boundaryCard_eq_sum_lineBoundaryCard {n : ℕ} (C K : Finset (Fin n → Bool)) :
    boundaryCard C K = ∑ i : Fin n, lineBoundaryCard C K i := by
  classical
  unfold boundaryCard lineBoundaryCard
  let E := (K ×ˢ (C \ K)).filter (fun p => ∃! i : Fin n, p.1 i ≠ p.2 i)
  have hbij : E.card = (Finset.univ.sigma (fun i : Fin n => K.filter (fun u => flip u i ∈ C \ K))).card := by
    refine Finset.card_bij (fun p hp => ⟨((Finset.mem_filter.mp hp).2).choose, p.1⟩) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, huniq⟩
      rcases Finset.mem_product.mp hprod with ⟨hu, hv⟩
      have hi := huniq.choose_spec
      have hflip : p.2 = flip p.1 huniq.choose := (unique_diff_iff_flip p.1 p.2 huniq.choose).mp hi
      rw [Finset.mem_sigma]
      exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hu, hflip ▸ hv⟩⟩
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 := (Finset.mem_filter.mp hp₁).2.choose_spec
      have h2 := (Finset.mem_filter.mp hp₂).2.choose_spec
      have hf1 : p₁.2 = flip p₁.1 (Finset.mem_filter.mp hp₁).2.choose :=
        (unique_diff_iff_flip p₁.1 p₁.2 _).mp h1
      have hf2 : p₂.2 = flip p₂.1 (Finset.mem_filter.mp hp₂).2.choose :=
        (unique_diff_iff_flip p₂.1 p₂.2 _).mp h2
      have hfst : (Finset.mem_filter.mp hp₁).2.choose = (Finset.mem_filter.mp hp₂).2.choose :=
        congrArg Sigma.fst h
      have hsnd : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd h
      exact Prod.ext hsnd (by rw [hf1, hf2, hfst, hsnd])
    · intro q hq
      rcases Finset.mem_sigma.mp hq with ⟨_, huf⟩
      rcases Finset.mem_filter.mp huf with ⟨hu, hfu⟩
      have hmem : (q.2, flip q.2 q.1) ∈ E := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_product.mpr ⟨hu, hfu⟩, (existsUnique_diff_iff_exists_flip _ _).mpr ⟨q.1, rfl⟩⟩
      refine ⟨(q.2, flip q.2 q.1), hmem, ?_⟩
      have hspec := (Finset.mem_filter.mp hmem).2.choose_spec
      have hqeq : (Finset.mem_filter.mp hmem).2.choose = q.1 := by
        have hfl := (unique_diff_iff_flip q.2 (flip q.2 q.1) _).mp hspec
        by_contra hne
        have := congrArg (fun f => f q.1) hfl
        simp [flip_self, flip_ne _ (Ne.symm hne)] at this
      exact Sigma.ext hqeq (by simp)
  rw [hbij, Finset.card_sigma]

private lemma finset_consec_card_le (S : Finset ℕ) (hne : S.Nonempty) :
    (S.filter (fun r => r + 1 ∈ S)).card ≤ S.card - 1 := by
  let m := S.max' hne
  have hm_mem : m ∈ S := Finset.max'_mem S hne
  have hm_not : m + 1 ∉ S := by
    intro h
    have := Finset.le_max' S (m + 1) h
    omega
  have hsub : S.filter (fun r => r + 1 ∈ S) ⊆ S.erase m := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrS, hr1S⟩
    refine Finset.mem_erase.mpr ⟨?_, hrS⟩
    intro heq; subst heq; exact hm_not hr1S
  calc (S.filter (fun r => r + 1 ∈ S)).card ≤ (S.erase m).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hm_mem

private lemma exists_edge_across_of_connected {n : ℕ} {K : Finset (Fin n → Bool)}
    (hconn : IsConnected K) {i : Fin n} {u v : Fin n → Bool}
    (hu : u ∈ K) (hv : v ∈ K) (hdiff : u i ≠ v i) :
    ∃ w ∈ K, flip w i ∈ K := by
  have hpath := hconn u hu v hv
  induction hpath with
  | refl => exact absurd rfl hdiff
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨hbK, hcK, j, rfl⟩
    by_cases hji : j = i
    · subst hji; exact ⟨b, hbK, hcK⟩
    · apply ih hbK
      rw [flip_ne b (Ne.symm hji)] at hdiff
      exact hdiff

private lemma substepA_bound {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset)
    (K : Finset (Fin n → Bool)) (hsub : K ⊆ chambers normal offset)
    (hconn : IsConnected K) (hnfl : NoFullLine (chambers normal offset) K) :
    let C := chambers normal offset
    let A := Finset.univ.filter (fun j : Fin n => 1 ≤ lineBoundaryCard C K j)
    let M := Finset.univ.filter (fun i : Fin n => ∃ u ∈ K, ∃ v ∈ K, u i ≠ v i)
    (M \ A).card + A.card ≤ boundaryCard C K := by
  intro C A M
  classical
  -- For each j ∈ A, let Bidx j be the set of ranks r < n of boundary edges on line j
  let Bidx : Fin n → Finset ℕ := fun j =>
    (Finset.univ.filter (fun r : Fin n =>
      (segChamber normal offset hgp j r true ∈ K ∧ segChamber normal offset hgp j r false ∉ K) ∨
      (segChamber normal offset hgp j r false ∈ K ∧ segChamber normal offset hgp j r true ∉ K))).image Fin.val
  have hBidx_card : ∀ j : Fin n, (Bidx j).card ≤ lineBoundaryCard C K j := by
    intro j
    let T := Finset.univ.filter (fun r : Fin n =>
      (segChamber normal offset hgp j r true ∈ K ∧ segChamber normal offset hgp j r false ∉ K) ∨
      (segChamber normal offset hgp j r false ∈ K ∧ segChamber normal offset hgp j r true ∉ K))
    have hcardT : (Bidx j).card = T.card := Finset.card_image_of_injective T Fin.val_injective
    rw [hcardT]
    unfold lineBoundaryCard
    let f : Fin n → (Fin n → Bool) := fun r =>
      if segChamber normal offset hgp j r true ∈ K then segChamber normal offset hgp j r true
      else segChamber normal offset hgp j r false
    have hsubf : T.image f ⊆ K.filter (fun u => flip u j ∈ C \ K) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
      rcases (Finset.mem_filter.mp hr).2 with ⟨ht, hf⟩ | ⟨hf, ht⟩
      · simp only [f, ht, ↓reduceIte]
        refine Finset.mem_filter.mpr ⟨ht, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
        · rw [flip_segChamber_self]; exact segChamber_mem normal offset hgp j r false
        · rw [flip_segChamber_self]; exact hf
      · simp only [f, ht, ↓reduceIte]
        refine Finset.mem_filter.mpr ⟨hf, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
        · rw [flip_segChamber_self]; exact segChamber_mem normal offset hgp j r true
        · rw [flip_segChamber_self]; exact ht
    have hinjf : Set.InjOn f (T : Set (Fin n)) := by
      intro r₁ _ r₂ _ heq
      apply segChamber_inj_rank normal offset hgp j
        (σ₁ := if segChamber normal offset hgp j r₁ true ∈ K then true else false)
        (σ₂ := if segChamber normal offset hgp j r₂ true ∈ K then true else false)
      intro k hkj
      dsimp only [f] at heq
      have hk := congrFun heq k
      split_ifs at hk ⊢ <;> exact hk
    calc T.card = (T.image f).card := (Finset.card_image_of_injOn hinjf).symm
      _ ≤ (K.filter (fun u => flip u j ∈ C \ K)).card := Finset.card_le_card hsubf
  -- For each i ∈ M \ A, produce (j, s) ∈ A.sigma (fun j => (Bidx j).filter (fun s => s + 1 ∈ Bidx j))
  -- with j ≠ i and s = rootRank j (lineRoot j i)!
  have hmap_ex : ∀ i ∈ M \ A, ∃ j ∈ A, j ≠ i ∧
      rootRank normal offset j (lineRoot normal offset j i) ∈ Bidx j ∧
      rootRank normal offset j (lineRoot normal offset j i) + 1 ∈ Bidx j := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hiM, hiNotA⟩
    have hbi0 : lineBoundaryCard C K i = 0 := by
      have : ¬ (1 ≤ lineBoundaryCard C K i) := fun h => hiNotA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      omega
    have hsame_side_i : ∀ r : Fin n,
        segChamber normal offset hgp i r true ∈ K ↔ segChamber normal offset hgp i r false ∈ K := by
      intro r
      have hno : ∀ u ∈ K, flip u i ∉ C \ K := by
        intro u hu hfu
        have hpos : 0 < lineBoundaryCard C K i :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hfu⟩⟩
        omega
      constructor
      · intro ht
        by_contra hf
        exact hno _ ht (Finset.mem_sdiff.mpr
          ⟨by rw [flip_segChamber_self]; exact segChamber_mem normal offset hgp i r false,
           by rw [flip_segChamber_self]; exact hf⟩)
      · intro hf
        by_contra ht
        exact hno _ hf (Finset.mem_sdiff.mpr
          ⟨by rw [flip_segChamber_self]; exact segChamber_mem normal offset hgp i r true,
           by rw [flip_segChamber_self]; exact ht⟩)
    -- Find r_in with segChamber i r_in true ∈ K
    rcases (Finset.mem_filter.mp hiM).2 with ⟨u, huK, v, hvK, huv⟩
    obtain ⟨w, hwK, hfwK⟩ := exists_edge_across_of_connected hconn huK hvK huv
    obtain ⟨r_in, hr_in⟩ := exists_segChamber_of_adj normal offset hgp (hsub hwK) (hsub hfwK)
    have hr_in_K : segChamber normal offset hgp i r_in true ∈ K := by
      cases hwi : w i
      · rw [hwi] at hr_in; exact (hsame_side_i r_in).mpr (hr_in ▸ hwK)
      · rw [hwi] at hr_in; exact hr_in ▸ hwK
    -- Find r_out with segChamber i r_out true ∉ K
    obtain ⟨c₀, hc₀C, hfc₀C, hc₀NotK⟩ := hnfl i
    obtain ⟨r_out, hr_out⟩ := exists_segChamber_of_adj normal offset hgp hc₀C hfc₀C
    have hr_out_notK : segChamber normal offset hgp i r_out true ∉ K := by
      cases hci : c₀ i
      · rw [hci] at hr_out; intro h; exact hc₀NotK (hr_out ▸ (hsame_side_i r_out).mp h)
      · rw [hci] at hr_out; intro h; exact hc₀NotK (hr_out ▸ h)
    -- Discrete IVT on Fin n: find r with r + 1 < n where membership in K changes!
    have hstep_i : ∃ r : ℕ, ∃ hr : r + 1 < n,
        (segChamber normal offset hgp i ⟨r, by omega⟩ true ∈ K ∧
         segChamber normal offset hgp i ⟨r + 1, hr⟩ true ∉ K) ∨
        (segChamber normal offset hgp i ⟨r, by omega⟩ true ∉ K ∧
         segChamber normal offset hgp i ⟨r + 1, hr⟩ true ∈ K) := by
      by_contra hall; push Not at hall
      have hconst : ∀ r : ℕ, (hr : r < n) →
          (segChamber normal offset hgp i ⟨r, hr⟩ true ∈ K ↔
           segChamber normal offset hgp i ⟨0, Fin.pos i⟩ true ∈ K) := by
        intro r
        induction r with
        | zero => intro _; exact Iff.rfl
        | succ r ih =>
          intro hr
          have hpair := hall r hr
          have hprev := ih (by omega)
          tauto
      have h1 := (hconst r_in.val r_in.isLt).mp hr_in_K
      have h2 := (hconst r_out.val r_out.isLt).mpr h1
      exact hr_out_notK h2
    obtain ⟨r, hr, hchg⟩ := hstep_i
    obtain ⟨j, hji, hflip_j⟩ := segChamber_succ_eq_flip normal offset hgp i hr
    -- Let u_t = segChamber i r true, u_f = segChamber i r false
    -- Both (u_t, flip u_t j) and (u_f, flip u_f j) cross line j between K and C \ K!
    have hmem_t : segChamber normal offset hgp i ⟨r, by omega⟩ true ∈ C :=
      segChamber_mem normal offset hgp i ⟨r, by omega⟩ true
    have hmem_f : segChamber normal offset hgp i ⟨r, by omega⟩ false ∈ C :=
      segChamber_mem normal offset hgp i ⟨r, by omega⟩ false
    have hmem_t1 : flip (segChamber normal offset hgp i ⟨r, by omega⟩ true) j ∈ C := by
      rw [← hflip_j true]; exact segChamber_mem normal offset hgp i ⟨r + 1, hr⟩ true
    have hmem_f1 : flip (segChamber normal offset hgp i ⟨r, by omega⟩ false) j ∈ C := by
      rw [← hflip_j false]; exact segChamber_mem normal offset hgp i ⟨r + 1, hr⟩ false
    obtain ⟨s₁, hs₁⟩ := exists_segChamber_of_adj normal offset hgp hmem_t hmem_t1
    obtain ⟨s₂, hs₂⟩ := exists_segChamber_of_adj normal offset hgp hmem_f hmem_f1
    -- Notice segChamber i r false = flip (segChamber i r true) i!
    have hflip_s : segChamber normal offset hgp j s₂ (segChamber normal offset hgp i ⟨r, by omega⟩ false j) =
        flip (segChamber normal offset hgp j s₁ (segChamber normal offset hgp i ⟨r, by omega⟩ true j)) i := by
      rw [← hs₁, ← hs₂, flip_segChamber_self]; rfl
    have hranks := segChamber_flip_ranks normal offset hgp hji.symm hflip_s
    -- Both s₁ and s₂ are in Bidx j!
    have hs_in_Bidx : ∀ (σ : Bool) (s : Fin n),
        segChamber normal offset hgp i ⟨r, by omega⟩ σ =
          segChamber normal offset hgp j s (segChamber normal offset hgp i ⟨r, by omega⟩ σ j) →
        s.val ∈ Bidx j := by
      intro σ s hs
      have h1in : segChamber normal offset hgp i ⟨r, by omega⟩ σ ∈ K ↔
          segChamber normal offset hgp i ⟨r, by omega⟩ true ∈ K := by
        cases σ
        · exact (hsame_side_i ⟨r, by omega⟩).symm
        · exact Iff.rfl
      have h2in : flip (segChamber normal offset hgp i ⟨r, by omega⟩ σ) j ∈ K ↔
          segChamber normal offset hgp i ⟨r + 1, hr⟩ true ∈ K := by
        rw [← hflip_j σ]
        cases σ
        · exact (hsame_side_i ⟨r + 1, hr⟩).symm
        · exact Iff.rfl
      refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩, rfl⟩
      have hflip_val : flip (segChamber normal offset hgp i ⟨r, by omega⟩ σ) j =
          segChamber normal offset hgp j s (!(segChamber normal offset hgp i ⟨r, by omega⟩ σ j)) := by
        rw [hs, flip_segChamber_self, segChamber_self]
      cases hval : segChamber normal offset hgp i ⟨r, by omega⟩ σ j
      · rw [hval] at hs hflip_val
        simp only [Bool.not_false] at hflip_val
        rcases hchg with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · right; exact ⟨hs ▸ h1in.mpr ha, fun h => hb (h2in.mp (hflip_val ▸ h))⟩
        · left; exact ⟨hflip_val ▸ h2in.mpr hb, fun h => ha (h1in.mp (hs ▸ h))⟩
      · rw [hval] at hs hflip_val
        simp only [Bool.not_true] at hflip_val
        rcases hchg with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · left; exact ⟨hs ▸ h1in.mpr ha, fun h => hb (h2in.mp (hflip_val ▸ h))⟩
        · right; exact ⟨hflip_val ▸ h2in.mpr hb, fun h => ha (h1in.mp (hs ▸ h))⟩
    have hs1_B : s₁.val ∈ Bidx j := hs_in_Bidx true s₁ hs₁
    have hs2_B : s₂.val ∈ Bidx j := hs_in_Bidx false s₂ hs₂
    have hjA : j ∈ A := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      have h1le : 1 ≤ (Bidx j).card := Finset.card_pos.mpr ⟨s₁.val, hs1_B⟩
      exact le_trans h1le (hBidx_card j)
    refine ⟨j, hjA, hji, ?_, ?_⟩
    · rcases hranks with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1 ▸ hs1_B
      · exact h1 ▸ hs2_B
    · rcases hranks with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 ▸ hs2_B
      · exact h2 ▸ hs1_B
  -- Now inject M \ A into A.sigma (fun j => (Bidx j).filter (fun s => s + 1 ∈ Bidx j))!
  let Target := A.sigma (fun j => (Bidx j).filter (fun s => s + 1 ∈ Bidx j))
  have hle_target : (M \ A).card ≤ Target.card := by
    let g : Fin n → Σ _ : Fin n, ℕ := fun i =>
      if h : i ∈ M \ A then
        let j := (hmap_ex i h).choose
        ⟨j, rootRank normal offset j (lineRoot normal offset j i)⟩
      else ⟨i, 0⟩
    have hsub_g : (M \ A).image g ⊆ Target := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      simp only [g, hi, ↓reduceDIte, Target, Finset.mem_sigma, Finset.mem_filter]
      have hspec := (hmap_ex i hi).choose_spec
      exact ⟨hspec.1, hspec.2.2.1, hspec.2.2.2⟩
    have hinj_g : Set.InjOn g ↑(M \ A) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have hi₁' : i₁ ∈ M \ A := by simpa using hi₁
      have hi₂' : i₂ ∈ M \ A := by simpa using hi₂
      simp only [g, hi₁', hi₂', ↓reduceDIte] at heq
      have h1 := (hmap_ex i₁ hi₁').choose_spec
      have h2 := (hmap_ex i₂ hi₂').choose_spec
      have hj_eq : (hmap_ex i₁ hi₁').choose = (hmap_ex i₂ hi₂').choose := congrArg Sigma.fst heq
      have hr_eq : rootRank normal offset (hmap_ex i₁ hi₁').choose
          (lineRoot normal offset (hmap_ex i₁ hi₁').choose i₁) =
          rootRank normal offset (hmap_ex i₂ hi₂').choose
          (lineRoot normal offset (hmap_ex i₂ hi₂').choose i₂) := by
        simpa using congrArg Sigma.snd heq
      rw [← hj_eq] at hr_eq
      exact rootRank_lineRoot_inj normal offset hgp (hmap_ex i₁ hi₁').choose
        h1.2.1.symm (hj_eq ▸ h2.2.1.symm) hr_eq
    calc (M \ A).card = ((M \ A).image g).card := (Finset.card_image_of_injOn hinj_g).symm
      _ ≤ Target.card := Finset.card_le_card hsub_g
  have htarget_le : Target.card + A.card ≤ ∑ j ∈ A, lineBoundaryCard C K j := by
    rw [Finset.card_sigma]
    have hsum_one : A.card = ∑ _j ∈ A, 1 := by simp
    rw [hsum_one, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    have hj_pos : 1 ≤ lineBoundaryCard C K j := (Finset.mem_filter.mp hj).2
    by_cases hBne : (Bidx j).Nonempty
    · have h1 := finset_consec_card_le (Bidx j) hBne
      have h2 := hBidx_card j
      have h3 : 1 ≤ (Bidx j).card := Finset.card_pos.mpr hBne
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hBne
      simp [hBne, hj_pos]
  have hsum_le : ∑ j ∈ A, lineBoundaryCard C K j ≤ boundaryCard C K := by
    rw [boundaryCard_eq_sum_lineBoundaryCard]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ A)
  omega

private lemma connected_bound :
    ∀ (n : ℕ) (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ),
      GeneralPosition normal offset →
      ∀ K : Finset (Fin n → Bool), K ⊆ chambers normal offset →
        K.Nonempty → IsConnected K →
        boundaryCard (chambers normal offset) K < n →
        NoFullLine (chambers normal offset) K →
        2 * K.card ≤ 2 + boundaryCard (chambers normal offset) K *
          (boundaryCard (chambers normal offset) K - 1) := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ _ _ hb _
    omega
  | succ m ih =>
    intro normal offset hgp K hsub hKne hconn hb hnfl
    classical
    let C := chambers normal offset
    set b := boundaryCard C K with hb_def
    let A := Finset.univ.filter (fun j : Fin (m + 1) => 1 ≤ lineBoundaryCard C K j)
    let M := Finset.univ.filter (fun i : Fin (m + 1) => ∃ u ∈ K, ∃ v ∈ K, u i ≠ v i)
    have hsubA : (M \ A).card + A.card ≤ b :=
      substepA_bound normal offset hgp K hsub hconn hnfl
    by_cases hAM : (A \ M).Nonempty
    · -- Case 1: some active line is not in M, so |M| ≤ b - 1!
      have hM_le : M.card + 1 ≤ b := by
        have h1 : (M \ A).card + (M ∩ A).card = M.card := Finset.card_sdiff_add_card_inter M A
        have h2 : (A \ M).card + (A ∩ M).card = A.card := Finset.card_sdiff_add_card_inter A M
        rw [Finset.inter_comm] at h2
        have h3 : 1 ≤ (A \ M).card := Finset.card_pos.mpr hAM
        omega
      -- Project K injectively to the |M|-line sub-arrangement C_M!
      let eM : Fin M.card ↪ Fin (m + 1) := (M.orderEmbOfFin rfl).toEmbedding
      have hgpM := gp_comp_emb normal offset hgp eM
      let projM : (Fin (m + 1) → Bool) → (Fin M.card → Bool) := fun s => s ∘ eM
      have hprojM_inj : Set.InjOn projM (K : Set (Fin (m + 1) → Bool)) := by
        intro u hu v hv heq
        ext i
        by_cases hiM : i ∈ M
        · have hrange := Finset.range_orderEmbOfFin M rfl
          have hi_rng : i ∈ Set.range (M.orderEmbOfFin rfl) := by rw [hrange]; exact hiM
          rcases hi_rng with ⟨k, hk⟩
          have := congrFun heq k
          simpa [projM, eM, hk] using this
        · by_contra hne
          exact hiM (Finset.mem_filter.mpr ⟨Finset.mem_univ i, u, hu, v, hv, hne⟩)
      have hprojM_sub : K.image projM ⊆ chambers (normal ∘ eM) (offset ∘ eM) := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨u, huK, rfl⟩
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (hsub huK)).2
        unfold chambers; rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, x, fun k => hx (eM k)⟩
      have hK_le : 2 * K.card ≤ 2 + M.card * (M.card + 1) := by
        have hc1 : K.card = (K.image projM).card := (Finset.card_image_of_injOn hprojM_inj).symm
        have hc2 : (K.image projM).card ≤ (chambers (normal ∘ eM) (offset ∘ eM)).card :=
          Finset.card_le_card hprojM_sub
        have hc3 := chambers_card_upper_bound M.card (normal ∘ eM) (offset ∘ eM) hgpM
        omega
      have hmul_le : M.card * (M.card + 1) ≤ b * (b - 1) := by
        have h1 : M.card ≤ b - 1 := by omega
        have h2 : M.card + 1 ≤ b := hM_le
        calc M.card * (M.card + 1) ≤ (b - 1) * b := Nat.mul_le_mul h1 h2
          _ = b * (b - 1) := Nat.mul_comm _ _
      show 2 * K.card ≤ 2 + b * (b - 1)
      omega
    · -- Case 2: A ⊆ M, so |M| ≤ b < m + 1; pick z ∉ M (hence z ∉ A) and delete line z!
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hAM
      have hM_le_b : M.card ≤ b := by
        have h1 : M.card = (M \ A).card + A.card := by
          rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hAM]
        omega
      have hb_lt : b < m + 1 := hb
      have hM_lt : M.card < (Finset.univ : Finset (Fin (m + 1))).card := by
        simp only [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨z, _, hzNotM⟩ := Finset.exists_mem_notMem_of_card_lt_card hM_lt
      have hzNotA : z ∉ A := fun h => hzNotM (hAM h)
      let emb : Fin m ↪ Fin (m + 1) := ⟨z.succAbove, z.succAbove_right_injective⟩
      have hgp' := gp_comp_emb normal offset hgp emb
      let C' := chambers (normal ∘ emb) (offset ∘ emb)
      let proj : (Fin (m + 1) → Bool) → (Fin m → Bool) := fun s => s ∘ emb
      let K' := K.image proj
      have hproj_inj : Set.InjOn proj (K : Set (Fin (m + 1) → Bool)) := by
        intro u hu v hv heq
        ext k
        by_cases hkz : k = z
        · subst hkz
          by_contra hne
          exact hzNotM (Finset.mem_filter.mpr ⟨Finset.mem_univ k, u, hu, v, hv, hne⟩)
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkz
          exact congrFun heq j
      have hK'_card : K'.card = K.card := Finset.card_image_of_injOn hproj_inj
      have hK'_sub : K' ⊆ C' := by
        intro c' hc'
        rcases Finset.mem_image.mp hc' with ⟨u, huK, rfl⟩
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (hsub huK)).2
        unfold C' chambers; rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, x, fun k => hx (emb k)⟩
      -- L = chambers of C' split by line z
      let L := C'.filter (fun c' => ∃ s ∈ C, s ∘ emb = c' ∧ flip s z ∈ C)
      have hK'_disj_L : Disjoint K' L := by
        rw [Finset.disjoint_left]
        intro c' hc'K' hc'L
        rcases Finset.mem_image.mp hc'K' with ⟨u, huK, rfl⟩
        rcases (Finset.mem_filter.mp hc'L).2 with ⟨s, hsC, hsproj, hfsC⟩
        have hfu_C : flip u z ∈ C := by
          by_cases hsz : s z = u z
          · have hsu : s = u := by
              ext k
              by_cases hkz : k = z
              · subst hkz; exact hsz
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkz
                exact congrFun hsproj j
            exact hsu ▸ hfsC
          · have hsu : s = flip u z := by
              ext k
              by_cases hkz : k = z
              · subst hkz; simp only [flip_self]
                cases h1 : s k <;> cases h2 : u k <;> simp_all
              · rw [flip_ne _ hkz]
                obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkz
                exact congrFun hsproj j
            exact hsu ▸ hsC
        by_cases hfu_K : flip u z ∈ K
        · exact hzNotM (Finset.mem_filter.mpr ⟨Finset.mem_univ z, u, huK, flip u z, hfu_K, by simp⟩)
        · have hpos : 1 ≤ lineBoundaryCard C K z :=
            Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huK, Finset.mem_sdiff.mpr ⟨hfu_C, hfu_K⟩⟩⟩
          exact hzNotA (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hpos⟩)
      -- If b = m, use K' ⊆ C' \ L directly!
      by_cases hbm : b = m
      · have hK'_sub_diff : K' ⊆ C' \ L := by
          intro c' hc'
          exact Finset.mem_sdiff.mpr ⟨hK'_sub hc', Finset.disjoint_left.mp hK'_disj_L hc'⟩
        have hL_sub : L ⊆ C' := Finset.filter_subset _ _
        have hL_ge : m + 1 ≤ L.card := split_chambers_card_ge normal offset hgp z
        have hC'_le : 2 * C'.card ≤ 2 + m * (m + 1) :=
          chambers_card_upper_bound m (normal ∘ emb) (offset ∘ emb) hgp'
        have hK'_le : K'.card ≤ C'.card - L.card := by
          rw [← Finset.card_sdiff_of_subset hL_sub]
          exact Finset.card_le_card hK'_sub_diff
        have hL_le_C' : L.card ≤ C'.card := Finset.card_le_card hL_sub
        have hbm_ge : 1 ≤ m := by
          have hpos : 1 ≤ b := by
            have hrem : (C \ K).Nonempty := by
              obtain ⟨c₀, hc₀C, _, hc₀NotK⟩ := hnfl z
              exact ⟨c₀, Finset.mem_sdiff.mpr ⟨hc₀C, hc₀NotK⟩⟩
            exact boundaryCard_pos_of_nonempty_proper normal offset hgp K hsub hKne hrem
          omega
        have harith : 2 + m * (m + 1) - 2 * (m + 1) ≤ 2 + m * (m - 1) := by
          cases m with
          | zero => omega
          | succ k =>
            have h1 : (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) := by ring
            have h2 : k + 1 - 1 = k := by omega
            rw [h2]; omega
        show 2 * K.card ≤ 2 + b * (b - 1)
        rw [hbm]
        omega
      · -- Otherwise b < m, so apply IH to K' in C'!
        have hb_lt_m : b < m := by omega
        have hK'_ne : K'.Nonempty := hKne.image proj
        have hK'_conn : IsConnected K' := by
          intro u' hu' v' hv'
          rcases Finset.mem_image.mp hu' with ⟨u, huK, rfl⟩
          rcases Finset.mem_image.mp hv' with ⟨v, hvK, rfl⟩
          have hpath := hconn u huK v hvK
          induction hpath with
          | refl => exact Relation.ReflTransGen.refl
          | @tail a c _ hac ihp =>
            rcases hac with ⟨haK, hcK, j, rfl⟩
            have hjz : j ≠ z := by
              intro hEq; subst hEq
              exact hzNotM (Finset.mem_filter.mpr ⟨Finset.mem_univ j, a, haK, flip a j, hcK, by simp⟩)
            obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjz
            have hadj' : adjIn K' (proj a) (proj (flip a (z.succAbove j'))) := by
              refine ⟨Finset.mem_image_of_mem proj haK, Finset.mem_image_of_mem proj hcK, j', ?_⟩
              ext k'
              by_cases hkj : k' = j'
              · subst hkj; simp [proj, emb, flip_self]
              · have hne : z.succAbove k' ≠ z.succAbove j' := fun h => hkj (z.succAbove_right_injective h)
                simp [proj, emb, flip_ne _ hne, flip_ne _ hkj]
            exact Relation.ReflTransGen.tail (ihp haK (Finset.mem_image_of_mem proj haK)) hadj'
        have hK'_nfl : NoFullLine C' K' := by
          intro w'
          let w := emb w'
          have hwz : w ≠ z := z.succAbove_ne w'
          let p := interPt normal offset w z
          let s : Fin (m + 1) → Bool := fun k =>
            if k = w then true else if k = z then true else decide (0 < affineForm normal offset k p)
          have hsC : s ∈ C := four_chambers_around_inter normal offset hgp hwz true true
          have hfsz : flip s z ∈ C := by
            have h := four_chambers_around_inter normal offset hgp hwz true false
            have heq : flip s z = (fun k =>
                if k = w then true else if k = z then false else decide (0 < affineForm normal offset k p)) := by
              ext k
              by_cases hkz : k = z
              · subst hkz; simp [s, hwz.symm]
              · simp [flip_ne _ hkz, s, hkz]
            exact heq ▸ h
          have hfsw : flip s w ∈ C := by
            have h := four_chambers_around_inter normal offset hgp hwz false true
            have heq : flip s w = (fun k =>
                if k = w then false else if k = z then true else decide (0 < affineForm normal offset k p)) := by
              ext k
              by_cases hkw : k = w
              · subst hkw; simp [s]
              · simp [flip_ne _ hkw, s, hkw]
            exact heq ▸ h
          have hs'_C' : proj s ∈ C' := by
            obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hsC).2
            unfold C' chambers; rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, x, fun k => hx (emb k)⟩
          have hfs'_C' : flip (proj s) w' ∈ C' := by
            have heq : flip (proj s) w' = proj (flip s w) := by
              ext k'
              by_cases hkw : k' = w'
              · subst hkw; simp [proj, emb, w]
              · have hne : emb k' ≠ w := fun h => hkw (emb.injective h)
                simp [proj, flip_ne _ hkw, flip_ne _ hne]
            rw [heq]
            obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hfsw).2
            unfold C' chambers; rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, x, fun k => hx (emb k)⟩
          have hs'_L : proj s ∈ L := Finset.mem_filter.mpr ⟨hs'_C', s, hsC, rfl, hfsz⟩
          have hs'_notK' : proj s ∉ K' := Finset.disjoint_right.mp hK'_disj_L hs'_L
          exact ⟨proj s, hs'_C', hfs'_C', hs'_notK'⟩
        have hb'_le : boundaryCard C' K' ≤ b := by
          unfold boundaryCard
          let E' := (K' ×ˢ (C' \ K')).filter (fun p => ∃! j' : Fin m, p.1 j' ≠ p.2 j')
          let E := (K ×ˢ (C \ K)).filter (fun p => ∃! j : Fin (m + 1), p.1 j ≠ p.2 j)
          have hlift : ∀ p' ∈ E', ∃ u ∈ K, proj u = p'.1 ∧ ∃ j' : Fin m,
              p'.2 = flip p'.1 j' ∧ flip u (emb j') ∈ C \ K := by
            intro p' hp'
            rcases Finset.mem_filter.mp hp' with ⟨hprod, huniq⟩
            rcases Finset.mem_product.mp hprod with ⟨hu'K', hv'Rem⟩
            rcases Finset.mem_sdiff.mp hv'Rem with ⟨hv'C', hv'NotK'⟩
            rcases (existsUnique_diff_iff_exists_flip p'.1 p'.2).mp huniq with ⟨j', hj'eq⟩
            rcases Finset.mem_image.mp hu'K' with ⟨u, huK, huproj⟩
            refine ⟨u, huK, huproj, j', hj'eq, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
            · -- Show flip u (emb j') ∈ C using exists_linePt_of_adj_across on C'!
              let j := emb j'
              have hjz : j ≠ z := z.succAbove_ne j'
              have hu'C' : proj u ∈ C' := hK'_sub (huproj ▸ hu'K')
              have hfu'C' : flip (proj u) j' ∈ C' := by rw [huproj, ← hj'eq]; exact hv'C'
              obtain ⟨t', hav', hline'⟩ := exists_linePt_of_adj_across (normal ∘ emb) (offset ∘ emb) hgp' hu'C' hfu'C'
              let p := linePt (normal ∘ emb) (offset ∘ emb) j' t'
              have hp_j : affineForm normal offset j p = 0 :=
                affineForm_linePt_self (normal ∘ emb) (offset ∘ emb) hgp' j' t'
              obtain ⟨t, ht⟩ := linePt_surj normal offset hgp j p hp_j
              have hp_other : ∀ k : Fin (m + 1), k ≠ j → k ≠ z →
                  decide (0 < affineForm normal offset k (linePt normal offset j t)) = u k ∧
                  t ≠ lineRoot normal offset j k := by
                intro k hkj hkz
                obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hkz
                have hk'j' : k' ≠ j' := fun h => hkj (congrArg emb h)
                have hsign := congrFun hline' k'
                simp only [proj, lineChamber, hk'j', ↓reduceIte] at hsign
                rw [ht]
                have hne0 : affineForm normal offset (emb k') p ≠ 0 := by
                  show affineForm (normal ∘ emb) (offset ∘ emb) k' p ≠ 0
                  rw [affineForm_linePt_other (normal ∘ emb) (offset ∘ emb) hgp' hk'j'.symm t']
                  exact mul_ne_zero (det2_ne_zero_of_gp (normal ∘ emb) (offset ∘ emb) hgp' hk'j'.symm)
                    (sub_ne_zero.mpr (hav' k' hk'j'))
                refine ⟨hsign.symm, ?_⟩
                intro hteq
                have h0 : affineForm normal offset (emb k') (linePt normal offset j t) = 0 := by
                  have hkj' : emb k' ≠ j := hkj
                  rw [affineForm_linePt_other normal offset hgp (Ne.symm hkj'), hteq]
                  simp [emb]
                rw [ht] at h0
                exact hne0 h0
              have ht_ne_z : t ≠ lineRoot normal offset j z := by
                intro hteq
                have hp_z : affineForm normal offset z p = 0 := by
                  rw [← ht, affineForm_linePt_other normal offset hgp hjz, hteq]; ring
                have hp_eq_inter : p = interPt normal offset j z := by
                  have hd := det2_ne_zero_of_gp normal offset hgp hjz
                  have h1 := hp_j; have h2 := hp_z
                  rw [affineForm_eq_dot2] at h1 h2; unfold dot2 at h1 h2
                  ext q; fin_cases q
                  · show p 0 = (offset j * normal z 1 - offset z * normal j 1) / det2 (normal j) (normal z)
                    field_simp [hd]; unfold det2; linear_combination normal z 1 * h1 - normal j 1 * h2
                  · show p 1 = (normal j 0 * offset z - normal z 0 * offset j) / det2 (normal j) (normal z)
                    field_simp [hd]; unfold det2; linear_combination -normal z 0 * h1 + normal j 0 * h2
                let s₁ : Fin (m + 1) → Bool := fun k =>
                  if k = j then u j else if k = z then true else decide (0 < affineForm normal offset k (interPt normal offset j z))
                have hs1C : s₁ ∈ C := four_chambers_around_inter normal offset hgp hjz (u j) true
                have hfs1C : flip s₁ z ∈ C := by
                  have h := four_chambers_around_inter normal offset hgp hjz (u j) false
                  have heq : flip s₁ z = (fun k =>
                      if k = j then u j else if k = z then false
                      else decide (0 < affineForm normal offset k (interPt normal offset j z))) := by
                    ext k
                    by_cases hkz : k = z
                    · subst hkz; simp [s₁, hjz.symm]
                    · simp [flip_ne _ hkz, s₁, hkz]
                  exact heq ▸ h
                have hs1_proj : s₁ ∘ emb = proj u := by
                  ext k'
                  by_cases hkj : k' = j'
                  · subst hkj; simp [s₁, proj, j]
                  · have hne_j : emb k' ≠ j := fun h => hkj (emb.injective h)
                    have hne_z : emb k' ≠ z := z.succAbove_ne k'
                    simp only [Function.comp_apply, s₁, hne_j, hne_z, ↓reduceIte, proj]
                    rw [← hp_eq_inter, ← ht]
                    exact (hp_other (emb k') hne_j hne_z).1
                have hu'_L : proj u ∈ L := Finset.mem_filter.mpr ⟨hu'C', s₁, hs1C, hs1_proj, hfs1C⟩
                exact Finset.disjoint_left.mp hK'_disj_L (Finset.mem_image_of_mem proj huK) hu'_L
              have ht_av : ∀ k : Fin (m + 1), k ≠ j → t ≠ lineRoot normal offset j k := by
                intro k hkj
                by_cases hkz : k = z
                · subst hkz; exact ht_ne_z
                · exact (hp_other k hkj hkz).2
              have hz_same : decide (0 < affineForm normal offset z (linePt normal offset j t)) = u z := by
                by_contra hne
                have hmem_fl : lineChamber normal offset j t (u j) ∈ C :=
                  linePt_mem_chambers normal offset hgp j t ht_av (u j)
                have heq_fl : lineChamber normal offset j t (u j) = flip u z := by
                  ext k
                  by_cases hkj : k = j
                  · subst hkj; simp [lineChamber, flip_ne _ hjz]
                  · by_cases hkz : k = z
                    · subst hkz
                      simp only [lineChamber, hkj, flip_self, ↓reduceIte]
                      cases h1 : decide (0 < affineForm normal offset k (linePt normal offset j t)) <;>
                        cases h2 : u k
                      · exact absurd (h1.trans h2.symm) hne
                      · rfl
                      · rfl
                      · exact absurd (h1.trans h2.symm) hne
                    · simp only [lineChamber, hkj, flip_ne _ hkz, ↓reduceIte]
                      exact (hp_other k hkj hkz).1
                have hfu_C : flip u z ∈ C := heq_fl ▸ hmem_fl
                have hu'_L : proj u ∈ L := Finset.mem_filter.mpr ⟨hu'C', u, hsub huK, rfl, hfu_C⟩
                exact Finset.disjoint_left.mp hK'_disj_L (Finset.mem_image_of_mem proj huK) hu'_L
              have hmem_flip : lineChamber normal offset j t (!(u j)) ∈ C :=
                linePt_mem_chambers normal offset hgp j t ht_av (!(u j))
              have heq_flip : lineChamber normal offset j t (!(u j)) = flip u j := by
                ext k
                by_cases hkj : k = j
                · subst hkj; simp [lineChamber]
                · by_cases hkz : k = z
                  · subst hkz; simp [lineChamber, hkj, flip_ne _ hkj, hz_same]
                  · simp [lineChamber, hkj, flip_ne _ hkj, (hp_other k hkj hkz).1]
              exact heq_flip ▸ hmem_flip
            · intro hfuK
              have hproj_fl : proj (flip u (emb j')) = p'.2 := by
                rw [hj'eq, ← huproj]
                ext k'
                by_cases hkj : k' = j'
                · subst hkj; simp [proj, emb]
                · have hne : emb k' ≠ emb j' := fun h => hkj (emb.injective h)
                  simp [proj, flip_ne _ hkj, flip_ne _ hne]
              exact hv'NotK' (hproj_fl ▸ Finset.mem_image_of_mem proj hfuK)
          -- Map E' injectively into E!
          let lift : ((Fin m → Bool) × (Fin m → Bool)) → ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) :=
            fun p' =>
              if h : p' ∈ E' then
                let u := (hlift p' h).choose
                let j' := (hlift p' h).choose_spec.2.2.choose
                (u, flip u (emb j'))
              else (fun _ => false, fun _ => false)
          have hlift_sub : E'.image lift ⊆ E := by
            intro q hq
            rcases Finset.mem_image.mp hq with ⟨p', hp', rfl⟩
            simp only [lift, hp', ↓reduceDIte]
            have hspec := (hlift p' hp').choose_spec
            have hj_spec := hspec.2.2.choose_spec
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hspec.1, hj_spec.2⟩,
              (existsUnique_diff_iff_exists_flip _ _).mpr ⟨emb hspec.2.2.choose, rfl⟩⟩
          have hlift_inj : Set.InjOn lift (E' : Set _) := by
            intro p₁ hp₁ p₂ hp₂ heq
            have hp₁' : p₁ ∈ E' := by simpa using hp₁
            have hp₂' : p₂ ∈ E' := by simpa using hp₂
            simp only [lift, hp₁', hp₂', ↓reduceDIte] at heq
            set u₁ := (hlift p₁ hp₁').choose
            set u₂ := (hlift p₂ hp₂').choose
            have h1 := (hlift p₁ hp₁').choose_spec
            have h2 := (hlift p₂ hp₂').choose_spec
            set j₁ := h1.2.2.choose
            set j₂ := h2.2.2.choose
            have hj1 := h1.2.2.choose_spec
            have hj2 := h2.2.2.choose_spec
            have hu_eq : u₁ = u₂ := congrArg Prod.fst heq
            have hfl_eq : flip u₁ (emb j₁) = flip u₂ (emb j₂) := congrArg Prod.snd heq
            have hp1_eq : p₁.1 = p₂.1 := h1.2.1.symm.trans ((congrArg proj hu_eq).trans h2.2.1)
            have hj_eq : j₁ = j₂ := by
              rw [hu_eq] at hfl_eq
              by_contra hne
              have hne_emb : emb j₁ ≠ emb j₂ := fun h => hne (emb.injective h)
              have := congrFun hfl_eq (emb j₁)
              simp [flip_self, flip_ne _ hne_emb] at this
            have hp2_eq : p₁.2 = p₂.2 := by
              rw [hj1.1, hj2.1]
              change flip p₁.1 j₁ = flip p₂.1 j₂
              rw [hp1_eq, hj_eq]
            exact Prod.ext hp1_eq hp2_eq
          calc E'.card = (E'.image lift).card := (Finset.card_image_of_injOn hlift_inj).symm
            _ ≤ E.card := Finset.card_le_card hlift_sub
        have hih' := ih (normal ∘ emb) (offset ∘ emb) hgp' K' hK'_sub hK'_ne hK'_conn
          (lt_of_le_of_lt hb'_le hb_lt_m) hK'_nfl
        have hmono : boundaryCard C' K' * (boundaryCard C' K' - 1) ≤ b * (b - 1) :=
          Nat.mul_le_mul hb'_le (Nat.sub_le_sub_right hb'_le 1)
        show 2 * K.card ≤ 2 + b * (b - 1)
        dsimp only [C'] at hmono
        omega

private lemma adjIn_symm {n : ℕ} {X : Finset (Fin n → Bool)} {u v : Fin n → Bool}
    (h : adjIn X u v) : adjIn X v u := by
  rcases h with ⟨hu, hv, i, rfl⟩
  exact ⟨hv, hu, i, by simp⟩

private lemma reflTransGen_adjIn_symm {n : ℕ} {X : Finset (Fin n → Bool)} {u v : Fin n → Bool}
    (h : Relation.ReflTransGen (adjIn X) u v) : Relation.ReflTransGen (adjIn X) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (adjIn_symm hbc) ih

private lemma no_full_line_bound {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) :
    ∀ (sz : ℕ) (X : Finset (Fin n → Bool)), X.card ≤ sz →
      X ⊆ chambers normal offset →
      boundaryCard (chambers normal offset) X < n →
      NoFullLine (chambers normal offset) X →
      2 * X.card ≤ 2 + boundaryCard (chambers normal offset) X *
        (boundaryCard (chambers normal offset) X - 1) := by
  intro sz
  induction sz with
  | zero =>
    intro X hsz _ _ _
    have : X.card = 0 := by omega
    omega
  | succ sz ih =>
    intro X hsz hsub hb hnfl
    classical
    by_cases hXempty : X = ∅
    · subst hXempty; simp
    · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hXempty
      let C := chambers normal offset
      let K := X.filter (fun v => Relation.ReflTransGen (adjIn X) x₀ v)
      let X' := X \ K
      have hK_sub_X : K ⊆ X := Finset.filter_subset _ _
      have hK_sub_C : K ⊆ C := Finset.Subset.trans hK_sub_X hsub
      have hX'_sub_X : X' ⊆ X := Finset.sdiff_subset
      have hX'_sub_C : X' ⊆ C := Finset.Subset.trans hX'_sub_X hsub
      have hx₀_K : x₀ ∈ K := Finset.mem_filter.mpr ⟨hx₀, Relation.ReflTransGen.refl⟩
      have hK_ne : K.Nonempty := ⟨x₀, hx₀_K⟩
      -- No edge between K and X'
      have hno_cross : ∀ u ∈ K, ∀ v ∈ X', ¬ (∃ i : Fin n, v = flip u i) := by
        rintro u hu v hv ⟨i, rfl⟩
        have hu_reach := (Finset.mem_filter.mp hu).2
        have hv_X := (Finset.mem_sdiff.mp hv).1
        have hv_notK := (Finset.mem_sdiff.mp hv).2
        have hreach : Relation.ReflTransGen (adjIn X) x₀ (flip u i) :=
          Relation.ReflTransGen.tail hu_reach ⟨(Finset.mem_filter.mp hu).1, hv_X, i, rfl⟩
        exact hv_notK (Finset.mem_filter.mpr ⟨hv_X, hreach⟩)
      have hK_conn : IsConnected K := by
        intro u hu v hv
        have h1 := reflTransGen_adjIn_symm (Finset.mem_filter.mp hu).2
        have h2 := (Finset.mem_filter.mp hv).2
        have hpath := Relation.ReflTransGen.trans h1 h2
        have hK_closed : ∀ a b, a ∈ K → adjIn X a b → adjIn K a b := by
          intro a b ha hab
          rcases hab with ⟨haX, hbX, i, rfl⟩
          have hbK : flip a i ∈ K :=
            Finset.mem_filter.mpr ⟨hbX, Relation.ReflTransGen.tail (Finset.mem_filter.mp ha).2 ⟨haX, hbX, i, rfl⟩⟩
          exact ⟨ha, hbK, i, rfl⟩
        have hlift : ∀ a b, a ∈ K → Relation.ReflTransGen (adjIn X) a b →
            Relation.ReflTransGen (adjIn K) a b := by
          intro a b ha hp
          induction hp with
          | refl => exact Relation.ReflTransGen.refl
          | @tail c d hac hcd ihp =>
            have hcK : c ∈ K := by
              have hrc := Relation.ReflTransGen.trans (Finset.mem_filter.mp ha).2 hac
              exact Finset.mem_filter.mpr ⟨hcd.1, hrc⟩
            exact Relation.ReflTransGen.tail ihp (hK_closed c d hcK hcd)
        exact hlift u v hu hpath
      -- Boundary additivity: boundaryCard C X = boundaryCard C K + boundaryCard C X'
      have hb_add : boundaryCard C X = boundaryCard C K + boundaryCard C X' := by
        rw [boundaryCard_eq_sum_lineBoundaryCard, boundaryCard_eq_sum_lineBoundaryCard,
            boundaryCard_eq_sum_lineBoundaryCard, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold lineBoundaryCard
        have hK_eq : K.filter (fun u => flip u i ∈ C \ K) = K.filter (fun u => flip u i ∈ C \ X) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨huK, hfuC, hfuNotK⟩
            refine ⟨huK, hfuC, fun hfuX => ?_⟩
            have hfuX' : flip u i ∈ X' := Finset.mem_sdiff.mpr ⟨hfuX, hfuNotK⟩
            exact hno_cross u huK (flip u i) hfuX' ⟨i, rfl⟩
          · rintro ⟨huK, hfuC, hfuNotX⟩
            exact ⟨huK, hfuC, fun hfuK => hfuNotX (hK_sub_X hfuK)⟩
        have hX'_eq : X'.filter (fun u => flip u i ∈ C \ X') = X'.filter (fun u => flip u i ∈ C \ X) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨huX', hfuC, hfuNotX'⟩
            refine ⟨huX', hfuC, fun hfuX => ?_⟩
            have hfuK : flip u i ∈ K := by
              by_contra hnotK
              exact hfuNotX' (Finset.mem_sdiff.mpr ⟨hfuX, hnotK⟩)
            exact hno_cross (flip u i) hfuK u huX' ⟨i, by simp⟩
          · rintro ⟨huX', hfuC, hfuNotX⟩
            exact ⟨huX', hfuC, fun hfuX' => hfuNotX (hX'_sub_X hfuX')⟩
        rw [hK_eq, hX'_eq]
        have hdisj : Disjoint (K.filter (fun u => flip u i ∈ C \ X))
            (X'.filter (fun u => flip u i ∈ C \ X)) := by
          rw [Finset.disjoint_left]
          intro u huK huX'
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp huX').1).2 (Finset.mem_filter.mp huK).1
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1
        ext u
        simp only [Finset.mem_union, Finset.mem_filter, X', Finset.mem_sdiff]
        tauto
      have hK_nfl : NoFullLine C K := by
        intro i
        obtain ⟨c, hcC, hfcC, hcNotX⟩ := hnfl i
        exact ⟨c, hcC, hfcC, fun h => hcNotX (hK_sub_X h)⟩
      have hX'_nfl : NoFullLine C X' := by
        intro i
        obtain ⟨c, hcC, hfcC, hcNotX⟩ := hnfl i
        exact ⟨c, hcC, hfcC, fun h => hcNotX (hX'_sub_X h)⟩
      have hK_bound : 2 * K.card ≤ 2 + boundaryCard C K * (boundaryCard C K - 1) :=
        connected_bound n normal offset hgp K hK_sub_C hK_ne hK_conn (by dsimp only [C] at hb_add ⊢; omega) hK_nfl
      have hX_card : X.card = K.card + X'.card := by
        have := Finset.card_sdiff_of_subset hK_sub_X
        have hle := Finset.card_le_card hK_sub_X
        dsimp only [X']; omega
      by_cases hX'empty : X' = ∅
      · rw [hX'empty] at hX_card hb_add
        have hb0 : boundaryCard C (∅ : Finset (Fin n → Bool)) = 0 := by simp [boundaryCard]
        rw [hb0] at hb_add
        simp only [Finset.card_empty, add_zero] at hX_card hb_add
        show 2 * X.card ≤ 2 + boundaryCard C X * (boundaryCard C X - 1)
        rw [hX_card, hb_add]
        exact hK_bound
      · have hX'_ne : X'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX'empty
        have hX'_sz : X'.card ≤ sz := by
          have h1 : 1 ≤ K.card := Finset.card_pos.mpr hK_ne
          omega
        have hX'_bound : 2 * X'.card ≤ 2 + boundaryCard C X' * (boundaryCard C X' - 1) :=
          ih X' hX'_sz hX'_sub_C (by dsimp only [C] at hb_add ⊢; omega) hX'_nfl
        -- Both boundaryCard C K ≥ 1 and boundaryCard C X' ≥ 1!
        have hbK_pos : 1 ≤ boundaryCard C K := by
          have hrem : (C \ K).Nonempty := by
            obtain ⟨y, hy⟩ := hX'_ne
            exact ⟨y, Finset.mem_sdiff.mpr ⟨hX'_sub_C hy, (Finset.mem_sdiff.mp hy).2⟩⟩
          exact boundaryCard_pos_of_nonempty_proper normal offset hgp K hK_sub_C hK_ne hrem
        have hbX'_pos : 1 ≤ boundaryCard C X' := by
          have hrem : (C \ X').Nonempty :=
            ⟨x₀, Finset.mem_sdiff.mpr ⟨hK_sub_C hx₀_K, fun h => (Finset.mem_sdiff.mp h).2 hx₀_K⟩⟩
          exact boundaryCard_pos_of_nonempty_proper normal offset hgp X' hX'_sub_C hX'_ne hrem
        -- Superadditivity: (2 + b₁(b₁-1)) + (2 + b₂(b₂-1)) ≤ 2 + (b₁+b₂)(b₁+b₂-1) for b₁, b₂ ≥ 1!
        have hsup : ∀ b₁ b₂ : ℕ, 1 ≤ b₁ → 1 ≤ b₂ →
            2 + b₁ * (b₁ - 1) + (2 + b₂ * (b₂ - 1)) ≤ 2 + (b₁ + b₂) * (b₁ + b₂ - 1) := by
          intro b₁ b₂ hb₁ hb₂
          cases b₁ with
          | zero => omega
          | succ a₁ =>
            cases b₂ with
            | zero => omega
            | succ a₂ =>
              have h1 : (a₁ + 1 + (a₂ + 1)) * (a₁ + 1 + (a₂ + 1) - 1) =
                  (a₁ + 1) * a₁ + (a₂ + 1) * a₂ + 2 * ((a₁ + 1) * (a₂ + 1)) := by
                have : a₁ + 1 + (a₂ + 1) - 1 = a₁ + a₂ + 1 := by omega
                rw [this]; ring
              have h2 : 1 ≤ (a₁ + 1) * (a₂ + 1) := Nat.mul_pos (Nat.succ_pos a₁) (Nat.succ_pos a₂)
              have h3 : a₁ + 1 - 1 = a₁ := by omega
              have h4 : a₂ + 1 - 1 = a₂ := by omega
              rw [h3, h4, h1]
              omega
        have hsup' := hsup (boundaryCard C K) (boundaryCard C X') hbK_pos hbX'_pos
        show 2 * X.card ≤ 2 + boundaryCard C X * (boundaryCard C X - 1)
        rw [hX_card, hb_add]
        omega

private lemma two_mul_card_le_of_half
    (n : ℕ) (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset)
    (S : Finset (Fin n → Bool)) (hsub : S ⊆ chambers normal offset)
    (hhalf : 2 * S.card ≤ (chambers normal offset).card) :
    2 * S.card ≤ 2 + boundaryCard (chambers normal offset) S *
      (boundaryCard (chambers normal offset) S - 1) := by
  classical
  let C := chambers normal offset
  let b := boundaryCard C S
  by_cases hbn : n ≤ b
  · -- Case 1: b ≥ n, immediate from 2 * |C| ≤ 2 + n * (n + 1)!
    have hCup : 2 * C.card ≤ 2 + n * (n + 1) := chambers_card_upper_bound n normal offset hgp
    have hnb : n * (n - 1) ≤ b * (b - 1) :=
      Nat.mul_le_mul hbn (Nat.sub_le_sub_right hbn 1)
    have hpoly : 2 + n * (n + 1) ≤ 4 + 2 * (n * (n - 1)) := by
      cases n with
      | zero => norm_num
      | succ k =>
        cases k with
        | zero => norm_num
        | succ m =>
          have h1 : (m + 2) * (m + 2 - 1) = (m + 2) * (m + 1) := by simp
          rw [h1]
          nlinarith
    show 2 * S.card ≤ 2 + b * (b - 1)
    dsimp only [C] at hCup hhalf
    omega
  · -- Case 2: b < n! Either S or C \ S has NoFullLine!
    have hblt : b < n := by omega
    by_cases hS_nfl : NoFullLine C S
    · exact no_full_line_bound normal offset hgp S.card S le_rfl hsub hblt hS_nfl
    · -- S contains a full line i₀, so C \ S has NoFullLine!
      unfold NoFullLine at hS_nfl
      push Not at hS_nfl
      obtain ⟨i₀, hi₀⟩ := hS_nfl
      have hCS_nfl : NoFullLine C (C \ S) := by
        intro i
        by_cases hii : i = i₀
        · subst hii
          have hmem := segChamber_mem normal offset hgp i ⟨0, Fin.pos i⟩ true
          have hflip : flip (segChamber normal offset hgp i ⟨0, Fin.pos i⟩ true) i ∈ C := by
            rw [flip_segChamber_self]; exact segChamber_mem normal offset hgp i ⟨0, Fin.pos i⟩ false
          have hinS : segChamber normal offset hgp i ⟨0, Fin.pos i⟩ true ∈ S := hi₀ _ hmem hflip
          exact ⟨_, hmem, hflip, fun h => (Finset.mem_sdiff.mp h).2 hinS⟩
        · let p := interPt normal offset i₀ i
          let s : Fin n → Bool := fun k =>
            if k = i₀ then true else if k = i then true else decide (0 < affineForm normal offset k p)
          have hsC : s ∈ C := four_chambers_around_inter normal offset hgp (Ne.symm hii) true true
          have hfs_i0 : flip s i₀ ∈ C := by
            have h := four_chambers_around_inter normal offset hgp (Ne.symm hii) false true
            have heq : flip s i₀ = (fun k =>
                if k = i₀ then false else if k = i then true
                else decide (0 < affineForm normal offset k p)) := by
              ext k
              by_cases hki0 : k = i₀
              · subst hki0; simp [s]
              · simp [flip_ne _ hki0, s, hki0]
            exact heq ▸ h
          have hfs_i : flip s i ∈ C := by
            have h := four_chambers_around_inter normal offset hgp (Ne.symm hii) true false
            have heq : flip s i = (fun k =>
                if k = i₀ then true else if k = i then false
                else decide (0 < affineForm normal offset k p)) := by
              ext k
              by_cases hki : k = i
              · subst hki; simp [s, hii]
              · simp [flip_ne _ hki, s, hki]
            exact heq ▸ h
          have hsS : s ∈ S := hi₀ s hsC hfs_i0
          exact ⟨s, hsC, hfs_i, fun h => (Finset.mem_sdiff.mp h).2 hsS⟩
      have hbCS : boundaryCard C (C \ S) = b := boundaryCard_compl C S hsub
      have hCS_bound := no_full_line_bound normal offset hgp (C \ S).card (C \ S) le_rfl
        Finset.sdiff_subset (hbCS ▸ hblt) hCS_nfl
      rw [hbCS] at hCS_bound
      have hS_le_CS : S.card ≤ (C \ S).card := by
        rw [Finset.card_sdiff_of_subset hsub]
        have : 2 * S.card ≤ C.card := hhalf
        omega
      show 2 * S.card ≤ 2 + b * (b - 1)
      omega

private lemma binomialSum_two_eq (k : ℝ) : binomialSum k 2 = 1 + k := by
  simp [binomialSum, realChoose, Finset.sum_range_succ]

private lemma binomialSum_three_eq (k : ℝ) : binomialSum k 3 = 1 + k * (k + 1) / 2 := by
  simp only [binomialSum, realChoose, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial]
  push_cast
  ring

end OMA.P_arxiv_2604_01061_R1_H1

theorem OMA.solution : OMA.R_arxiv_2604_01061_R1.H1 := by
  intro n normal offset hgp selected hsub hhalf k hk hcard
  rw [OMA.P_arxiv_2604_01061_R1_H1.binomialSum_two_eq]
  rw [show (2 + 1 : ℕ) = 3 by rfl, OMA.P_arxiv_2604_01061_R1_H1.binomialSum_three_eq] at hcard
  have hnat := OMA.P_arxiv_2604_01061_R1_H1.two_mul_card_le_of_half n normal offset hgp
    selected hsub hhalf
  set b : ℕ := OMA.S_arxiv_2604_01061.boundaryCard (OMA.S_arxiv_2604_01061.chambers normal offset) selected
  have hreal : (2 * selected.card : ℝ) ≤ (2 + b * (b - 1) : ℕ) := by
    exact_mod_cast hnat
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have h2card : (2 * selected.card : ℝ) = 2 + k * (k + 1) := by
    rw [hcard]; ring
  have hb2 : 2 ≤ b := by
    by_contra hlt
    have hb1 : b ≤ 1 := by omega
    have hprod0 : b * (b - 1) = 0 := by
      have : b = 0 ∨ b = 1 := by omega
      rcases this with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hprod0, add_zero] at hreal
    rw [h2card] at hreal
    push_cast at hreal
    nlinarith
  have hcast : ((2 + b * (b - 1) : ℕ) : ℝ) = 2 + (b : ℝ) * ((b : ℝ) - 1) := by
    push_cast [Nat.cast_sub (show 1 ≤ b by omega)]
    ring
  rw [h2card, hcast] at hreal
  have hfactor : (k - ((b : ℝ) - 1)) * (k + (b : ℝ)) ≤ 0 := by nlinarith
  have hpos : 0 < k + (b : ℝ) := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
    linarith
  have hle : k - ((b : ℝ) - 1) ≤ 0 := nonpos_of_mul_nonpos_left hfactor hpos
  linarith
