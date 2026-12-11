import OMAReductions.R_mo_333673_R1

-- Step mo-333673.R1.H1: hypothesis H1 of reduction mo-333673.R1
-- Credit: @walterreade

namespace OMA.Mo333673H1

open scoped BigOperators
open OMA.S_mo_333673

/-! ### Section 1: Good chart covers and combinators -/

private def IsGoodChart (r : ℕ) (φ : ℝ → Point) : Prop :=
  ContDiffOn ℝ r φ (Set.Ioo 0 1) ∧
    ∀ j ≤ r, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin 2,
      |iteratedDeriv j (fun u => φ u a) t| ≤ 1

private def IsGoodCover (r : ℕ) (S : Set Point) (M : ℕ) : Prop :=
  ∃ (m : ℕ) (φ : Fin m → ℝ → Point),
    m ≤ M ∧
    S = (⋃ i, φ i '' Set.Ioo 0 1) ∧
    ∀ i : Fin m, IsGoodChart r (φ i)

private lemma isGoodCover_mono {r M₁ M₂ : ℕ} {S : Set Point}
    (h : IsGoodCover r S M₁) (hle : M₁ ≤ M₂) : IsGoodCover r S M₂ := by
  rcases h with ⟨m, φ, hm, hS, hφ⟩
  exact ⟨m, φ, hm.trans hle, hS, hφ⟩

private lemma isGoodCover_mono_order {r r' M : ℕ} {S : Set Point}
    (hr : r ≤ r') (h : IsGoodCover r' S M) : IsGoodCover r S M := by
  rcases h with ⟨m, φ, hm, hS, hφ⟩
  refine ⟨m, φ, hm, hS, fun i => ?_⟩
  refine ⟨(hφ i).1.of_le (by exact_mod_cast hr), fun j hj t ht a => (hφ i).2 j (hj.trans hr) t ht a⟩

private lemma isGoodCover_empty (r : ℕ) : IsGoodCover r ∅ 0 := by
  refine ⟨0, Fin.elim0, le_rfl, ?_, fun i => Fin.elim0 i⟩
  simp

private lemma isGoodCover_singleton {r : ℕ} {x : Point} (hx : x ∈ square 0 1) :
    IsGoodCover r {x} 1 := by
  refine ⟨1, fun _ _ => x, le_rfl, ?_, fun _ => ?_⟩
  · ext y
    simp only [Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro rfl
      exact ⟨0, 1 / 2, by constructor <;> norm_num, rfl⟩
    · rintro ⟨_, _, _, rfl⟩
      rfl
  · refine ⟨contDiffOn_const, fun j _ t _ a => ?_⟩
    cases j with
    | zero =>
      simp only [iteratedDeriv_zero]
      have ha := hx a
      simp only [Pi.zero_apply, zero_add] at ha
      rw [abs_of_nonneg ha.1]
      exact ha.2
    | succ k =>
      simp [iteratedDeriv_const]

private lemma isGoodCover_union {r M₁ M₂ : ℕ} {S₁ S₂ : Set Point}
    (h₁ : IsGoodCover r S₁ M₁) (h₂ : IsGoodCover r S₂ M₂) :
    IsGoodCover r (S₁ ∪ S₂) (M₁ + M₂) := by
  rcases h₁ with ⟨m₁, φ₁, hm₁, hS₁, hφ₁⟩
  rcases h₂ with ⟨m₂, φ₂, hm₂, hS₂, hφ₂⟩
  refine ⟨m₁ + m₂, Fin.append φ₁ φ₂, Nat.add_le_add hm₁ hm₂, ?_, ?_⟩
  · rw [hS₁, hS₂]
    ext y
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, ht, rfl⟩)
      · exact ⟨Fin.castAdd m₂ i, t, ht, by simp [Fin.append_left]⟩
      · exact ⟨Fin.natAdd m₁ j, t, ht, by simp [Fin.append_right]⟩
    · rintro ⟨k, t, ht, rfl⟩
      refine Fin.addCases (fun i => Or.inl ⟨i, t, ht, by simp [Fin.append_left]⟩)
        (fun j => Or.inr ⟨j, t, ht, by simp [Fin.append_right]⟩) k
  · intro k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa [Fin.append_left] using hφ₁ i
    · simpa [Fin.append_right] using hφ₂ j

private lemma isGoodCover_biUnion_finset {ι : Type*} [DecidableEq ι] {r : ℕ}
    (s : Finset ι) (S : ι → Set Point) (M : ι → ℕ)
    (h : ∀ i ∈ s, IsGoodCover r (S i) (M i)) :
    IsGoodCover r (⋃ i ∈ s, S i) (∑ i ∈ s, M i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using isGoodCover_empty r
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have heq : (⋃ i ∈ insert a s, S i) = S a ∪ (⋃ i ∈ s, S i) := by
      ext x
      simp
    rw [heq]
    exact isGoodCover_union (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma isGoodCover_biUnion_list {ι : Type*} {r : ℕ}
    (L : List ι) (S : ι → Set Point) (M : ℕ)
    (h : ∀ i ∈ L, IsGoodCover r (S i) M) :
    IsGoodCover r (⋃ i ∈ L, S i) (L.length * M) := by
  induction L with
  | nil =>
    simpa using isGoodCover_empty r
  | cons a t ih =>
    have heq : (⋃ i ∈ a :: t, S i) = S a ∪ (⋃ i ∈ t, S i) := by
      ext x
      simp
    rw [heq, List.length_cons, Nat.add_mul, one_mul, add_comm]
    exact isGoodCover_union (h a List.mem_cons_self)
      (ih fun i hi => h i (List.mem_cons_of_mem a hi))

private lemma isGoodCover_of_subset_finset {r K : ℕ} {S : Set Point} {F : Finset Point}
    (hS_sq : S ⊆ square 0 1) (hS_sub : S ⊆ F) (hF : F.card ≤ K) :
    IsGoodCover r S K := by
  classical
  let G : Finset Point := F.filter (fun x => x ∈ S)
  have hGS : S = ⋃ x ∈ G, ({x} : Set Point) := by
    ext x
    simp only [G, Set.mem_iUnion, Set.mem_singleton_iff, Finset.mem_filter]
    constructor
    · intro hx
      exact ⟨x, ⟨hS_sub hx, hx⟩, rfl⟩
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩
      exact hy
  rw [hGS]
  have hcov := isGoodCover_biUnion_finset (r := r) G (fun x => {x}) (fun _ => 1) fun x hx => by
    have hxS : x ∈ S := (Finset.mem_filter.mp hx).2
    exact isGoodCover_singleton (r := r) (hS_sq hxS)
  refine isGoodCover_mono hcov ?_
  simpa using (Finset.card_filter_le F (fun x => x ∈ S)).trans hF

private def swapEquiv : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

private def swapPt (x : Point) : Point := x ∘ swapEquiv

private lemma swapPt_apply (x : Point) (a : Fin 2) : swapPt x a = x (swapEquiv a) := rfl

private lemma swapPt_involutive (x : Point) : swapPt (swapPt x) = x := by
  funext a
  simp [swapPt, swapEquiv]

private lemma swapPt_mem_square_iff (x : Point) : swapPt x ∈ square 0 1 ↔ x ∈ square 0 1 := by
  constructor <;> intro h a
  · have := h (swapEquiv a)
    simpa [swapPt, swapEquiv] using this
  · simpa [swapPt, swapEquiv] using h (swapEquiv a)

private lemma isGoodChart_swapPt {r : ℕ} {φ : ℝ → Point} (hφ : IsGoodChart r φ) :
    IsGoodChart r (swapPt ∘ φ) := by
  refine ⟨?_, ?_⟩
  · rw [contDiffOn_pi]
    intro a
    exact (contDiffOn_pi.mp hφ.1) (swapEquiv a)
  · intro j hj t ht a
    exact hφ.2 j hj t ht (swapEquiv a)

private lemma isGoodCover_swapPt {r M : ℕ} {S : Set Point} (h : IsGoodCover r S M) :
    IsGoodCover r (swapPt '' S) M := by
  rcases h with ⟨m, φ, hm, hS, hφ⟩
  refine ⟨m, fun i => swapPt ∘ φ i, hm, ?_, fun i => isGoodChart_swapPt (hφ i)⟩
  rw [hS, Set.image_iUnion]
  congr 1
  ext i
  rw [Set.image_comp]

private lemma isGoodCover_vertical_segment {r : ℕ} {x₀ : ℝ} (hx₀0 : 0 ≤ x₀) (hx₀1 : x₀ ≤ 1) :
    IsGoodCover r {x ∈ square 0 1 | x 0 = x₀} 3 := by
  have hdec : {x ∈ square 0 1 | x 0 = x₀} =
      ({![x₀, 0]} ∪ {![x₀, 1]}) ∪ (fun t => ![x₀, t]) '' Set.Ioo 0 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨hsq, hx0⟩
      have h1 := hsq 1
      simp only [Pi.zero_apply, zero_add] at h1
      rcases eq_or_lt_of_le h1.1 with h0 | h0pos
      · left; left
        funext a; fin_cases a <;> simp [hx0, ← h0]
      · rcases eq_or_lt_of_le h1.2 with h1eq | h1lt
        · left; right
          funext a; fin_cases a <;> simp [hx0, h1eq]
        · right
          refine ⟨x 1, ⟨h0pos, h1lt⟩, ?_⟩
          funext a; fin_cases a <;> simp [hx0]
    · rintro ((rfl | rfl) | ⟨t, ⟨ht0, ht1⟩, rfl⟩)
      · refine ⟨fun a => ?_, by simp⟩
        fin_cases a <;> simp [hx₀0, hx₀1]
      · refine ⟨fun a => ?_, by simp⟩
        fin_cases a <;> simp [hx₀0, hx₀1]
      · refine ⟨fun a => ?_, by simp⟩
        fin_cases a <;> simp [hx₀0, hx₀1, ht0.le, ht1.le]
  rw [hdec]
  have hpt0 : (![x₀, 0] : Point) ∈ square 0 1 := fun a => by fin_cases a <;> simp [hx₀0, hx₀1]
  have hpt1 : (![x₀, 1] : Point) ∈ square 0 1 := fun a => by fin_cases a <;> simp [hx₀0, hx₀1]
  have hopen : IsGoodCover r ((fun t => ![x₀, t]) '' Set.Ioo 0 1) 1 := by
    refine ⟨1, fun _ t => ![x₀, t], le_rfl, by ext y; simp, fun _ => ?_⟩
    refine ⟨?_, ?_⟩
    · rw [contDiffOn_pi]
      intro a
      fin_cases a
      · exact contDiffOn_const
      · exact contDiffOn_id
    · intro j _ t ht a
      fin_cases a
      · change |iteratedDeriv j (fun _ : ℝ => x₀) t| ≤ 1
        cases j with
        | zero =>
          simp only [iteratedDeriv_zero]
          rw [abs_of_nonneg hx₀0]
          exact hx₀1
        | succ k =>
          simp [iteratedDeriv_const]
      · change |iteratedDeriv j (fun u : ℝ => u) t| ≤ 1
        cases j with
        | zero =>
          simp only [iteratedDeriv_zero]
          rw [abs_of_nonneg ht.1.le]
          exact ht.2.le
        | succ k =>
          cases k with
          | zero =>
            simp
          | succ m =>
            have h1 : iteratedDeriv (m + 2) (fun u : ℝ => u) t = 0 := by
              have hid : (fun u : ℝ => u) = id := rfl
              rw [hid, iteratedDeriv_succ', deriv_id', iteratedDeriv_const]
              simp
            rw [h1]
            simp
  exact isGoodCover_union (isGoodCover_union (isGoodCover_singleton hpt0) (isGoodCover_singleton hpt1))
    hopen

/-! ### Section 2: Polynomial algebra, factorization, and uniform Bezout bound -/

private noncomputable def swapPoly : PlanePolynomial ≃ₐ[ℝ] PlanePolynomial :=
  MvPolynomial.renameEquiv ℝ swapEquiv

private lemma eval_swapPoly (p : PlanePolynomial) (x : Point) :
    MvPolynomial.eval x (swapPoly p) = MvPolynomial.eval (swapPt x) p := by
  change MvPolynomial.eval x (MvPolynomial.rename swapEquiv p) = _
  rw [MvPolynomial.eval_rename]
  rfl

private lemma eval_swapPt_swapPoly (p : PlanePolynomial) (x : Point) :
    MvPolynomial.eval (swapPt x) (swapPoly p) = MvPolynomial.eval x p := by
  rw [eval_swapPoly, swapPt_involutive]

private lemma swapPoly_involutive (p : PlanePolynomial) : swapPoly (swapPoly p) = p := by
  change MvPolynomial.rename swapEquiv (MvPolynomial.rename swapEquiv p) = p
  rw [MvPolynomial.rename_rename]
  have hcomp : (swapEquiv : Fin 2 → Fin 2) ∘ swapEquiv = id := by
    funext a; simp [swapEquiv]
  rw [hcomp, MvPolynomial.rename_id]
  rfl

private lemma swapPoly_totalDegree (p : PlanePolynomial) :
    (swapPoly p).totalDegree = p.totalDegree :=
  MvPolynomial.totalDegree_renameEquiv swapEquiv p

private lemma unitCurve_swapPoly (p : PlanePolynomial) :
    swapPt '' unitCurve (swapPoly p) = unitCurve p := by
  ext x
  simp only [Set.mem_image, unitCurve, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨hy_sq, hy_ev⟩, rfl⟩
    exact ⟨(swapPt_mem_square_iff y).mpr hy_sq, by rwa [eval_swapPoly] at hy_ev⟩
  · intro ⟨hx_sq, hx_ev⟩
    refine ⟨swapPt x, ⟨(swapPt_mem_square_iff x).mpr hx_sq, ?_⟩, swapPt_involutive x⟩
    rwa [eval_swapPt_swapPoly]

private lemma pderiv_swapPoly (i : Fin 2) (p : PlanePolynomial) :
    MvPolynomial.pderiv i (swapPoly p) = swapPoly (MvPolynomial.pderiv (swapEquiv i) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [swapPoly, MvPolynomial.renameEquiv_apply]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, Derivation.leibniz, hp, smul_eq_mul]
    have hX : swapPoly (MvPolynomial.X j) = MvPolynomial.X (swapEquiv j) := by
      simp [swapPoly, MvPolynomial.renameEquiv_apply]
    rw [hX, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
    fin_cases i <;> fin_cases j <;>
      simp [swapEquiv, swapPoly, MvPolynomial.renameEquiv_apply, Pi.single_apply]

private lemma totalDegree_pderiv_le (i : Fin 2) (p : PlanePolynomial) :
    (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro m hm
  have hnz : MvPolynomial.coeff m (MvPolynomial.pderiv i p) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hnz
  have hcoeff : MvPolynomial.coeff (m + Finsupp.single i 1) p ≠ 0 := by
    intro h0
    apply hnz
    simp [h0]
  have hmem : m + Finsupp.single i 1 ∈ p.support := MvPolynomial.mem_support_iff.mpr hcoeff
  have hle := MvPolynomial.le_totalDegree hmem
  have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

private lemma totalDegree_pderiv_lt (i : Fin 2) (p : PlanePolynomial)
    (h : MvPolynomial.pderiv i p ≠ 0) :
    (MvPolynomial.pderiv i p).totalDegree < p.totalDegree := by
  have hne : (MvPolynomial.pderiv i p).support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
  have hpos : 0 < p.totalDegree := by
    rcases hne with ⟨m, hm⟩
    have hnz : MvPolynomial.coeff m (MvPolynomial.pderiv i p) ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_pderiv] at hnz
    have hcoeff : MvPolynomial.coeff (m + Finsupp.single i 1) p ≠ 0 := fun h0 => hnz (by simp [h0])
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)
    have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    omega
  rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hpos]
  intro m hm
  have hnz : MvPolynomial.coeff m (MvPolynomial.pderiv i p) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hnz
  have hcoeff : MvPolynomial.coeff (m + Finsupp.single i 1) p ≠ 0 := fun h0 => hnz (by simp [h0])
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)
  have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

private lemma not_dvd_pderiv (i : Fin 2) (p : PlanePolynomial)
    (h : MvPolynomial.pderiv i p ≠ 0) : ¬ p ∣ MvPolynomial.pderiv i p := by
  rintro ⟨q, hq⟩
  have hp0 : p ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact h hq
  have hdeg := congrArg MvPolynomial.totalDegree hq
  rw [MvPolynomial.totalDegree_mul_of_isDomain hp0 hq0] at hdeg
  have hlt := totalDegree_pderiv_lt i p h
  omega

private lemma exists_irreducible_factors (n : ℕ) :
    ∀ p : PlanePolynomial, p ≠ 0 → p.totalDegree ≤ n →
      ∃ L : List PlanePolynomial,
        L.length ≤ p.totalDegree ∧
        (∀ q ∈ L, Irreducible q ∧ 1 ≤ q.totalDegree ∧ q.totalDegree ≤ p.totalDegree) ∧
        unitCurve p = ⋃ q ∈ L, unitCurve q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hp0 hpn
    by_cases hdeg0 : p.totalDegree = 0
    · have hpC : p = MvPolynomial.C (p.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
      have hc0 : p.coeff 0 ≠ 0 := fun h => hp0 (by rw [hpC, h, map_zero])
      refine ⟨[], by simp, by simp, ?_⟩
      ext x
      rw [hpC]
      simp [unitCurve, hc0]
    · have hdegpos : 1 ≤ p.totalDegree := Nat.one_le_iff_ne_zero.mpr hdeg0
      by_cases hirr : Irreducible p
      · refine ⟨[p], by simpa using hdegpos, ?_, ?_⟩
        · intro q hq
          simp only [List.mem_singleton] at hq
          subst hq
          exact ⟨hirr, hdegpos, le_rfl⟩
        · ext x; simp
      · have hnotunit : ¬ IsUnit p := by
          rintro ⟨u, hu⟩
          have hmul : p * (u⁻¹ : PlanePolynomialˣ) = 1 := by
            rw [← hu]; exact Units.mul_inv u
          have hu0 : ((u⁻¹ : PlanePolynomialˣ) : PlanePolynomial) ≠ 0 := Units.ne_zero _
          have hd := congrArg MvPolynomial.totalDegree hmul
          rw [MvPolynomial.totalDegree_mul_of_isDomain hp0 hu0,
            show (1 : PlanePolynomial) = MvPolynomial.C 1 from rfl, MvPolynomial.totalDegree_C] at hd
          omega
        rw [irreducible_iff] at hirr
        push Not at hirr
        obtain ⟨a, b, hab, ha_nu, hb_nu⟩ := hirr hnotunit
        have ha0 : a ≠ 0 := fun h => hp0 (by rw [hab, h, zero_mul])
        have hb0 : b ≠ 0 := fun h => hp0 (by rw [hab, h, mul_zero])
        have ha_pos : 1 ≤ a.totalDegree := by
          by_contra h
          have ha_deg0 : a.totalDegree = 0 := by omega
          have haC : a = MvPolynomial.C (a.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha_deg0
          have hc0 : a.coeff 0 ≠ 0 := fun h0 => ha0 (by rw [haC, h0, map_zero])
          rw [haC] at ha_nu
          exact ha_nu ((isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
        have hb_pos : 1 ≤ b.totalDegree := by
          by_contra h
          have hb_deg0 : b.totalDegree = 0 := by omega
          have hbC : b = MvPolynomial.C (b.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb_deg0
          have hc0 : b.coeff 0 ≠ 0 := fun h0 => hb0 (by rw [hbC, h0, map_zero])
          rw [hbC] at hb_nu
          exact hb_nu ((isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
        have hdeg_eq : p.totalDegree = a.totalDegree + b.totalDegree := by
          rw [hab, MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0]
        obtain ⟨La, hLa_len, hLa_mem, hLa_cov⟩ := ih a.totalDegree (by omega) a ha0 le_rfl
        obtain ⟨Lb, hLb_len, hLb_mem, hLb_cov⟩ := ih b.totalDegree (by omega) b hb0 le_rfl
        refine ⟨La ++ Lb, ?_, ?_, ?_⟩
        · rw [List.length_append, hdeg_eq]
          exact Nat.add_le_add hLa_len hLb_len
        · intro q hq
          rw [List.mem_append] at hq
          rcases hq with hq | hq
          · rcases hLa_mem q hq with ⟨h1, h2, h3⟩
            exact ⟨h1, h2, by omega⟩
          · rcases hLb_mem q hq with ⟨h1, h2, h3⟩
            exact ⟨h1, h2, by omega⟩
        · have huc : unitCurve p = unitCurve a ∪ unitCurve b := by
            ext x
            simp only [unitCurve, Set.mem_ofPred_eq, Set.mem_union, hab, map_mul, mul_eq_zero]
            tauto
          rw [huc, hLa_cov, hLb_cov]
          ext x
          simp only [Set.mem_union, Set.mem_iUnion, List.mem_append]
          constructor
          · rintro (⟨q, hq, hx⟩ | ⟨q, hq, hx⟩)
            · exact ⟨q, Or.inl hq, hx⟩
            · exact ⟨q, Or.inr hq, hx⟩
          · rintro ⟨q, hq | hq, hx⟩
            · exact Or.inl ⟨q, hq, hx⟩
            · exact Or.inr ⟨q, hq, hx⟩

private noncomputable def asPolyX :
    PlanePolynomial ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
  (MvPolynomial.finSuccEquiv ℝ 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)))

private noncomputable def asPolyY :
    PlanePolynomial ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
  swapPoly.trans asPolyX

private lemma coeff_asPolyX (p : PlanePolynomial) (i j : ℕ) :
    ((asPolyX p).coeff i).coeff j =
      p.coeff ((Finsupp.single (default : Fin 1) j).cons i) := by
  change ((Polynomial.map (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv ℝ 1 p)).coeff i).coeff j = _
  rw [Polynomial.coeff_map]
  exact (MvPolynomial.coeff_uniqueAlgEquiv _ _ _).trans
    (MvPolynomial.finSuccEquiv_coeff_coeff _ _ _)

private lemma coeff_natDegree_asPolyX_le (p : PlanePolynomial) (i : ℕ) :
    ((asPolyX p).coeff i).natDegree ≤ p.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_asPolyX]
  by_contra hn
  have hm := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)
  have he : (((Finsupp.single (default : Fin 1) j).cons i : Fin 2 →₀ ℕ).sum fun _ e => e) =
      i + j := by rw [Finsupp.sum_cons]; simp
  rw [he] at hm
  omega

private lemma natDegree_asPolyX_le (p : PlanePolynomial) :
    (asPolyX p).natDegree ≤ p.totalDegree := by
  change ((MvPolynomial.finSuccEquiv ℝ 1 p).map
      (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom).natDegree ≤ _
  rw [Polynomial.natDegree_map_eq_of_injective
    (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).injective, MvPolynomial.natDegree_finSuccEquiv]
  exact p.degreeOf_le_totalDegree 0

private lemma eval_asPolyX (p : PlanePolynomial) (x : Point) :
    ((asPolyX p).map (Polynomial.evalRingHom (x 1))).eval (x 0) =
      MvPolynomial.eval x p := by
  have hx : x = Fin.cons (x 0) (fun _ : Fin 1 => x 1) := by
    funext j; fin_cases j <;> rfl
  conv_rhs => rw [hx, MvPolynomial.eval_eq_eval_mv_eval']
  have he : (Polynomial.evalRingHom (x 1)).comp
      (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom =
      MvPolynomial.eval (fun _ : Fin 1 => x 1) := by
    apply RingHom.ext
    intro f
    exact MvPolynomial.eval₂_uniqueAlgEquiv (σ := Fin 1) (f := f)
      (φ := RingHom.id ℝ) (a := fun _ => x 1)
  change ((Polynomial.map (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom _).map
    (Polynomial.evalRingHom (x 1))).eval (x 0) = _
  rw [Polynomial.map_map, he]
  rfl

private lemma eval_asPolyY (p : PlanePolynomial) (x : Point) :
    ((asPolyY p).map (Polynomial.evalRingHom (x 0))).eval (x 1) =
      MvPolynomial.eval x p := by
  have h := eval_asPolyX (swapPoly p) (swapPt x)
  rw [eval_swapPt_swapPoly] at h
  have h0 : swapPt x 0 = x 1 := rfl
  have h1 : swapPt x 1 = x 0 := rfl
  rw [h0, h1] at h
  exact h

private lemma natDegree_asPolyY_le (p : PlanePolynomial) :
    (asPolyY p).natDegree ≤ p.totalDegree := by
  calc
    (asPolyY p).natDegree = (asPolyX (swapPoly p)).natDegree := rfl
    _ ≤ (swapPoly p).totalDegree := natDegree_asPolyX_le _
    _ = p.totalDegree := swapPoly_totalDegree p

private lemma asPolyX_X0 : asPolyX (MvPolynomial.X 0) = Polynomial.X := by
  simp [asPolyX, MvPolynomial.finSuccEquiv_X_zero]

private lemma asPolyX_X1 : asPolyX (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  change (Polynomial.map (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.X (Fin.succ 0)))) = Polynomial.C Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  congr 1
  simp [MvPolynomial.uniqueAlgEquiv]

private lemma asPolyY_X0 : asPolyY (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  have h : swapPoly (MvPolynomial.X 0) = MvPolynomial.X 1 := by
    simp [swapPoly, MvPolynomial.renameEquiv_apply, swapEquiv]
  change asPolyX (swapPoly (MvPolynomial.X 0)) = _
  rw [h, asPolyX_X1]

private lemma asPolyY_X1 : asPolyY (MvPolynomial.X 1) = Polynomial.X := by
  have h : swapPoly (MvPolynomial.X 1) = MvPolynomial.X 0 := by
    simp [swapPoly, MvPolynomial.renameEquiv_apply, swapEquiv]
  change asPolyX (swapPoly (MvPolynomial.X 1)) = _
  rw [h, asPolyX_X0]

private lemma asPolyY_C (a : ℝ) : asPolyY (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
  change asPolyY (algebraMap ℝ PlanePolynomial a) = _
  rw [AlgEquiv.commutes]
  rfl

private lemma asPolyY_pderiv1 (p : PlanePolynomial) :
    asPolyY (MvPolynomial.pderiv 1 p) = (asPolyY p).derivative := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [asPolyY_C, Polynomial.derivative_C]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p j hp =>
    fin_cases j
    · change asPolyY (MvPolynomial.pderiv 1 (p * MvPolynomial.X 0)) =
        (asPolyY (p * MvPolynomial.X 0)).derivative
      simp only [map_mul, Derivation.leibniz, hp, smul_eq_mul, Polynomial.derivative_mul,
        asPolyY_X0, Polynomial.derivative_C, MvPolynomial.pderiv_X, Pi.single_apply, map_add]
      norm_num
      ring
    · change asPolyY (MvPolynomial.pderiv 1 (p * MvPolynomial.X 1)) =
        (asPolyY (p * MvPolynomial.X 1)).derivative
      simp only [map_mul, Derivation.leibniz, hp, smul_eq_mul, Polynomial.derivative_mul,
        asPolyY_X1, Polynomial.derivative_X, MvPolynomial.pderiv_X, Pi.single_apply, map_add]
      norm_num
      ring

private lemma pderiv1_eq_zero_iff_natDegree_asPolyY_eq_zero (p : PlanePolynomial) :
    MvPolynomial.pderiv 1 p = 0 ↔ (asPolyY p).natDegree = 0 := by
  constructor
  · intro h
    have hd : (asPolyY p).derivative = 0 := by
      rw [← asPolyY_pderiv1, h, map_zero]
    exact Polynomial.derivative_eq_zero.mp hd
  · intro h
    have hd : (asPolyY p).derivative = 0 := Polynomial.derivative_eq_zero.mpr h
    rw [← asPolyY_pderiv1] at hd
    exact (asPolyY.injective) (hd.trans (map_zero asPolyY).symm)

private lemma isGoodCover_of_pderiv1_eq_zero {r d : ℕ} (p : PlanePolynomial)
    (hp0 : p ≠ 0) (hd : p.totalDegree ≤ d) (hpy : MvPolynomial.pderiv 1 p = 0) :
    IsGoodCover r (unitCurve p) (3 * d) := by
  classical
  have hdeg0 : (asPolyY p).natDegree = 0 :=
    (pderiv1_eq_zero_iff_natDegree_asPolyY_eq_zero p).mp hpy
  let f : Polynomial ℝ := (asPolyY p).coeff 0
  have hpC : asPolyY p = Polynomial.C f := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hf0 : f ≠ 0 := by
    intro h0
    apply hp0
    apply asPolyY.injective
    rw [hpC, h0, map_zero, map_zero]
  have hfdeg : f.natDegree ≤ d := by
    have h1 : f.natDegree ≤ (swapPoly p).totalDegree := coeff_natDegree_asPolyX_le (swapPoly p) 0
    rw [swapPoly_totalDegree] at h1
    exact h1.trans hd
  have hev : ∀ x : Point, MvPolynomial.eval x p = f.eval (x 0) := by
    intro x
    rw [← eval_asPolyY, hpC]
    simp [Polynomial.evalRingHom]
  let R : Finset ℝ := f.roots.toFinset.filter (fun t => 0 ≤ t ∧ t ≤ 1)
  have huc : unitCurve p = ⋃ x₀ ∈ R, {x ∈ square 0 1 | x 0 = x₀} := by
    ext x
    simp only [unitCurve, Set.mem_ofPred_eq, Set.mem_iUnion, R, Finset.mem_filter,
      Multiset.mem_toFinset, Polynomial.mem_roots hf0, Polynomial.IsRoot.def, hev]
    constructor
    · rintro ⟨hsq, hf_ev⟩
      have h0 := hsq 0
      simp only [Pi.zero_apply, zero_add] at h0
      exact ⟨x 0, ⟨hf_ev, h0.1, h0.2⟩, hsq, rfl⟩
    · rintro ⟨x₀, ⟨hf_ev, _, _⟩, hsq, rfl⟩
      exact ⟨hsq, hf_ev⟩
  rw [huc]
  have hcov := isGoodCover_biUnion_finset (r := r) R (fun x₀ => {x ∈ square 0 1 | x 0 = x₀}) (fun _ => 3)
    fun x₀ hx₀ => by
      have hmem := (Finset.mem_filter.mp hx₀).2
      exact isGoodCover_vertical_segment (r := r) hmem.1 hmem.2
  refine isGoodCover_mono hcov ?_
  simp only [Finset.sum_const, smul_eq_mul]
  have hRcard : R.card ≤ d := by
    calc
      R.card ≤ f.roots.toFinset.card := Finset.card_filter_le _ _
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ ≤ d := hfdeg
  rw [mul_comm]
  exact Nat.mul_le_mul_left 3 hRcard

private lemma isGoodCover_of_pderiv0_eq_zero {r d : ℕ} (p : PlanePolynomial)
    (hp0 : p ≠ 0) (hd : p.totalDegree ≤ d) (hpx : MvPolynomial.pderiv 0 p = 0) :
    IsGoodCover r (unitCurve p) (3 * d) := by
  have hsp0 : swapPoly p ≠ 0 := fun h => hp0 (swapPoly.injective (h.trans (map_zero swapPoly).symm))
  have hspd : (swapPoly p).totalDegree ≤ d := by rw [swapPoly_totalDegree]; exact hd
  have hspy : MvPolynomial.pderiv 1 (swapPoly p) = 0 := by
    rw [pderiv_swapPoly]
    have h1 : swapEquiv 1 = 0 := rfl
    rw [h1, hpx, map_zero]
  rw [← unitCurve_swapPoly p]
  exact isGoodCover_swapPt (isGoodCover_of_pderiv1_eq_zero (swapPoly p) hsp0 hspd hspy)

private lemma sliceY_ne_zero {p : PlanePolynomial}
    (hp : Irreducible p) (hpy : MvPolynomial.pderiv 1 p ≠ 0) (x₀ : ℝ) :
    (asPolyY p).map (Polynomial.evalRingHom x₀) ≠ 0 := by
  intro hzero
  have hdvd_coeff : ∀ i : ℕ, (Polynomial.X - Polynomial.C x₀) ∣ (asPolyY p).coeff i := by
    intro i
    have hci : ((asPolyY p).coeff i).eval x₀ = 0 := by
      have h := congrArg (fun g => Polynomial.coeff g i) hzero
      simpa [Polynomial.coeff_map, Polynomial.evalRingHom] using h
    exact Polynomial.dvd_iff_isRoot.mpr hci
  have hdvdP : Polynomial.C (Polynomial.X - Polynomial.C x₀) ∣ asPolyY p := by
    let quotCoeff : ℕ → Polynomial ℝ := fun i =>
      if h : (asPolyY p).coeff i = 0 then 0 else Classical.choose (hdvd_coeff i)
    have hq_spec : ∀ i, (asPolyY p).coeff i = (Polynomial.X - Polynomial.C x₀) * quotCoeff i := by
      intro i
      simp only [quotCoeff]
      split_ifs with hi
      · simp [hi]
      · exact Classical.choose_spec (hdvd_coeff i)
    refine ⟨Polynomial.ofFinsupp ⟨(asPolyY p).support, quotCoeff, ?_⟩, ?_⟩
    · intro i
      simp only [Polynomial.mem_support_iff, ne_eq]
      constructor
      · intro hi hq0
        apply hi
        rw [hq_spec i, hq0, mul_zero]
      · intro hq0 hi
        apply hq0
        simp [quotCoeff, hi]
    · apply Polynomial.ext
      intro i
      rw [Polynomial.coeff_C_mul]
      change (asPolyY p).coeff i = (Polynomial.X - Polynomial.C x₀) * quotCoeff i
      exact hq_spec i
  have hdvd_p : (MvPolynomial.X 0 - MvPolynomial.C x₀) ∣ p := by
    have hlin : asPolyY (MvPolynomial.X 0 - MvPolynomial.C x₀) =
        Polynomial.C (Polynomial.X - Polynomial.C x₀) := by
      simp [map_sub, asPolyY_X0, asPolyY_C]
    rw [← hlin] at hdvdP
    exact (map_dvd_iff asPolyY).mp hdvdP
  obtain ⟨u, hu⟩ := hdvd_p
  have hlin_nu : ¬ IsUnit (MvPolynomial.X 0 - MvPolynomial.C x₀ : PlanePolynomial) := by
    rintro ⟨v, hv⟩
    have hmul : (MvPolynomial.X 0 - MvPolynomial.C x₀ : PlanePolynomial) *
        (v⁻¹ : PlanePolynomialˣ) = 1 := by rw [← hv]; exact Units.mul_inv v
    have hlin0 : (MvPolynomial.X 0 - MvPolynomial.C x₀ : PlanePolynomial) ≠ 0 := by
      intro h0
      have h1 := congrArg (MvPolynomial.eval ![x₀ + 1, 0]) h0
      simp at h1
    have hd := congrArg MvPolynomial.totalDegree hmul
    rw [MvPolynomial.totalDegree_mul_of_isDomain hlin0 (Units.ne_zero _),
      show (1 : PlanePolynomial) = MvPolynomial.C 1 from rfl, MvPolynomial.totalDegree_C] at hd
    have hdeg1 : (MvPolynomial.X 0 - MvPolynomial.C x₀ : PlanePolynomial).totalDegree = 1 := by
      have h1 := congrArg (MvPolynomial.pderiv 0) (rfl : (MvPolynomial.X 0 - MvPolynomial.C x₀ : PlanePolynomial) = _)
      have hnz : MvPolynomial.pderiv 0 (MvPolynomial.X 0 - MvPolynomial.C x₀ : PlanePolynomial) ≠ 0 := by
        simp [MvPolynomial.pderiv_X]
      have hlt := totalDegree_pderiv_lt 0 _ hnz
      have hle : (MvPolynomial.X 0 - MvPolynomial.C x₀ : PlanePolynomial).totalDegree ≤ 1 := by
        calc _ ≤ max (MvPolynomial.X (0 : Fin 2) : PlanePolynomial).totalDegree
              (MvPolynomial.C x₀ : PlanePolynomial).totalDegree := MvPolynomial.totalDegree_sub _ _
          _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
      omega
    omega
  have hu_unit : IsUnit u := (hp.isUnit_or_isUnit hu).resolve_left hlin_nu
  have hu_deg0 : u.totalDegree = 0 := by
    rcases hu_unit with ⟨v, rfl⟩
    have hmul : ((v : PlanePolynomial) * (v⁻¹ : PlanePolynomialˣ)) = 1 := Units.mul_inv v
    have hd := congrArg MvPolynomial.totalDegree hmul
    rw [MvPolynomial.totalDegree_mul_of_isDomain (Units.ne_zero v) (Units.ne_zero v⁻¹),
      show (1 : PlanePolynomial) = MvPolynomial.C 1 from rfl, MvPolynomial.totalDegree_C] at hd
    omega
  have huC : u = MvPolynomial.C (u.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hu_deg0
  apply hpy
  rw [hu, huC]
  simp [Derivation.leibniz, MvPolynomial.pderiv_X]

private lemma not_dvd_X_sub_C {p : PlanePolynomial}
    (hp : Irreducible p) (hpx : MvPolynomial.pderiv 0 p ≠ 0) (hpy : MvPolynomial.pderiv 1 p ≠ 0)
    (i : Fin 2) (c : ℝ) : ¬ p ∣ (MvPolynomial.X i - MvPolynomial.C c) := by
  rintro ⟨q, hq⟩
  have hlin0 : (MvPolynomial.X i - MvPolynomial.C c : PlanePolynomial) ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => c + 1)) h0
    simp at h1
  have hq0 : q ≠ 0 := fun h0 => hlin0 (by rw [hq, h0, mul_zero])
  have hdeg_lin : (MvPolynomial.X i - MvPolynomial.C c : PlanePolynomial).totalDegree ≤ 1 := by
    calc _ ≤ max (MvPolynomial.X i : PlanePolynomial).totalDegree
          (MvPolynomial.C c : PlanePolynomial).totalDegree := MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  have hp_pos : 1 ≤ p.totalDegree := by
    have := totalDegree_pderiv_lt 0 p hpx; omega
  have hdeg := congrArg MvPolynomial.totalDegree hq
  rw [MvPolynomial.totalDegree_mul_of_isDomain hp.ne_zero hq0] at hdeg
  have hq_deg0 : q.totalDegree = 0 := by omega
  let a : ℝ := q.coeff 0
  have hqC : q = MvPolynomial.C a := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq_deg0
  have ha0 : a ≠ 0 := fun h0 => hq0 (by rw [hqC, h0, map_zero])
  have hp_eq : p = MvPolynomial.C a⁻¹ * (MvPolynomial.X i - MvPolynomial.C c) := by
    rw [hq, hqC, mul_left_comm, ← MvPolynomial.C_mul, inv_mul_cancel₀ ha0, map_one, mul_one]
  fin_cases i
  · apply hpy
    rw [hp_eq]
    simp [Derivation.leibniz, MvPolynomial.pderiv_X]
  · apply hpx
    rw [hp_eq]
    simp [Derivation.leibniz, MvPolynomial.pderiv_X]

private lemma natDegree_det_le {n L : ℕ}
    (M : Matrix (Fin n) (Fin n) (Polynomial ℝ))
    (hM : ∀ i j, (M i j).natDegree ≤ L) :
    M.det.natDegree ≤ n * L := by
  classical
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have hs : (Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i).natDegree =
      (∏ i : Fin n, M (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp [h]
    · simp [h, Units.neg_smul]
  rw [hs]
  calc
    _ ≤ ∑ i : Fin n, (M (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum fun i _ => hM _ _
    _ = n * L := by simp

private lemma resultant_natDegree_le (f g : Polynomial (Polynomial ℝ)) (L : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ L) (hg : ∀ i, (g.coeff i).natDegree ≤ L) :
    (f.resultant g).natDegree ≤ (f.natDegree + g.natDegree) * L := by
  apply natDegree_det_le
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hg _
    · simp
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hf _
    · simp

private lemma nonzero_resultant (f g : Polynomial (Polynomial ℝ))
    (hf : Irreducible f) (hfpos : f.natDegree ≠ 0) (hdiv : ¬ f ∣ g) :
    f.resultant g ≠ 0 := by
  let K := FractionRing (Polynomial ℝ)
  let a := algebraMap (Polynomial ℝ) K
  have ha := IsFractionRing.injective (Polynomial ℝ) K
  have hprim := hf.isPrimitive hfpos
  have hfi : Irreducible (f.map a) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hf
  have hnd : ¬ f.map a ∣ g.map a :=
    fun h => hdiv ((hprim.dvd_iff_fraction_map_dvd_fraction_map K).mpr h)
  have hc : IsCoprime (f.map a) (g.map a) :=
    (hfi.isCoprime_or_dvd _).resolve_right hnd
  have hr := Polynomial.resultant_ne_zero _ _ hc
  rw [Polynomial.natDegree_map_eq_of_injective ha, Polynomial.natDegree_map_eq_of_injective ha,
    Polynomial.resultant_map_map] at hr
  exact fun h => hr (by rw [h, map_zero])

private lemma eval_resultant_eq_zero (f g : Polynomial (Polynomial ℝ))
    (hfpos : f.natDegree ≠ 0) (x y : ℝ)
    (hf : (f.map (Polynomial.evalRingHom x)).eval y = 0)
    (hg : (g.map (Polynomial.evalRingHom x)).eval y = 0) :
    (f.resultant g).eval x = 0 := by
  obtain ⟨u, v, -, -, huv⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (.inl hfpos)
  have h := congrArg (fun t : Polynomial (Polynomial ℝ) =>
    (t.map (Polynomial.evalRingHom x)).eval y) huv
  change (Polynomial.evalRingHom x) (f.resultant g) = 0
  simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    hf, hg, zero_mul, zero_add] using h.symm

private lemma bezout_x_bound (d k : ℕ) (p q : PlanePolynomial)
    (hp : Irreducible p) (hdiv : ¬ p ∣ q)
    (hd : p.totalDegree ≤ d) (hk : q.totalDegree ≤ k) :
    ∃ X : Finset ℝ, X.card ≤ (d + k + 1) * max d k ∧
      ∀ x : Point, MvPolynomial.eval x p = 0 → MvPolynomial.eval x q = 0 → x 0 ∈ X := by
  classical
  let f := asPolyY p
  let g := asPolyY q
  have hf : Irreducible f := hp.map asPolyY
  have hfg : ¬ f ∣ g := fun h => hdiv ((map_dvd_iff asPolyY).mp h)
  have fcoeff (i : ℕ) : (f.coeff i).natDegree ≤ max d k := by
    have h1 := coeff_natDegree_asPolyX_le (swapPoly p) i
    rw [swapPoly_totalDegree] at h1
    exact h1.trans (hd.trans (le_max_left _ _))
  have gcoeff (i : ℕ) : (g.coeff i).natDegree ≤ max d k := by
    have h1 := coeff_natDegree_asPolyX_le (swapPoly q) i
    rw [swapPoly_totalDegree] at h1
    exact h1.trans (hk.trans (le_max_right _ _))
  suffices hpoly : ∃ r : Polynomial ℝ, r ≠ 0 ∧ r.natDegree ≤ (d + k + 1) * max d k ∧
      ∀ x : Point, MvPolynomial.eval x p = 0 → MvPolynomial.eval x q = 0 → r.eval (x 0) = 0 by
    rcases hpoly with ⟨r, hr0, hrdeg, hrev⟩
    refine ⟨r.roots.toFinset, ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' r)).trans hrdeg,
      fun x hpx hqx => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr0).mpr (hrev x hpx hqx))⟩
  by_cases hf0 : f.natDegree = 0
  · have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hf0
    refine ⟨f.coeff 0, fun hz => hf.ne_zero (by simpa [hz] using hfC), ?_, ?_⟩
    · have hsize : 1 ≤ d + k + 1 := by omega
      exact (fcoeff 0).trans (by simpa only [one_mul] using Nat.mul_le_mul_right (max d k) hsize)
    · intro x hx _
      have h : (f.map (Polynomial.evalRingHom (x 0))).eval (x 1) = 0 :=
        (eval_asPolyY p x).trans hx
      calc
        (f.coeff 0).eval (x 0) =
            ((Polynomial.C (f.coeff 0)).map (Polynomial.evalRingHom (x 0))).eval (x 1) := by
          simp [Polynomial.evalRingHom]
        _ = 0 := by rw [← hfC]; exact h
  · refine ⟨f.resultant g, nonzero_resultant f g hf hf0 hfg, ?_, ?_⟩
    · apply (resultant_natDegree_le f g _ fcoeff gcoeff).trans
      apply Nat.mul_le_mul_right
      have hfd : f.natDegree ≤ d := (natDegree_asPolyY_le p).trans hd
      have hgk : g.natDegree ≤ k := (natDegree_asPolyY_le q).trans hk
      omega
    · intro x hx hqx
      exact eval_resultant_eq_zero f g hf0 (x 0) (x 1)
        ((eval_asPolyY p x).trans hx) ((eval_asPolyY q x).trans hqx)

/-! ### Section 3: Implicit derivative polynomials and smooth curve differentiation -/

private noncomputable def derivPoly (p : PlanePolynomial) : ℕ → PlanePolynomial
  | 0 => 0
  | 1 => -MvPolynomial.pderiv 0 p
  | k + 2 =>
    let px := MvPolynomial.pderiv 0 p
    let py := MvPolynomial.pderiv 1 p
    let Q := derivPoly p (k + 1)
    py * (MvPolynomial.pderiv 0 Q * py - MvPolynomial.pderiv 1 Q * px) -
      MvPolynomial.C ((2 * (k + 1) - 1 : ℕ) : ℝ) * Q *
        (MvPolynomial.pderiv 0 py * py - MvPolynomial.pderiv 1 py * px)

private noncomputable def derivPolySwap (p : PlanePolynomial) (k : ℕ) : PlanePolynomial :=
  swapPoly (derivPoly (swapPoly p) k)

private lemma totalDegree_derivPoly_le (p : PlanePolynomial) (d : ℕ) (hd : p.totalDegree ≤ d) :
    ∀ k : ℕ, 1 ≤ k → (derivPoly p k).totalDegree ≤ (2 * k - 1) * d := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [derivPoly, MvPolynomial.totalDegree_neg]
      calc
        (MvPolynomial.pderiv 0 p).totalDegree ≤ p.totalDegree := totalDegree_pderiv_le 0 p
        _ ≤ d := hd
        _ = (2 * 1 - 1) * d := by omega
    | succ n =>
      have hQ : (derivPoly p (n + 1)).totalDegree ≤ (2 * (n + 1) - 1) * d := ih (by omega)
      have hpx : (MvPolynomial.pderiv 0 p).totalDegree ≤ d := (totalDegree_pderiv_le 0 p).trans hd
      have hpy : (MvPolynomial.pderiv 1 p).totalDegree ≤ d := (totalDegree_pderiv_le 1 p).trans hd
      have hQ0 : (MvPolynomial.pderiv 0 (derivPoly p (n + 1))).totalDegree ≤ (2 * (n + 1) - 1) * d :=
        (totalDegree_pderiv_le 0 _).trans hQ
      have hQ1 : (MvPolynomial.pderiv 1 (derivPoly p (n + 1))).totalDegree ≤ (2 * (n + 1) - 1) * d :=
        (totalDegree_pderiv_le 1 _).trans hQ
      have hpy0 : (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 p)).totalDegree ≤ d :=
        (totalDegree_pderiv_le 0 _).trans hpy
      have hpy1 : (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 p)).totalDegree ≤ d :=
        (totalDegree_pderiv_le 1 _).trans hpy
      simp only [derivPoly]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have hsub : (MvPolynomial.pderiv 0 (derivPoly p (n + 1)) * MvPolynomial.pderiv 1 p -
            MvPolynomial.pderiv 1 (derivPoly p (n + 1)) * MvPolynomial.pderiv 0 p).totalDegree ≤
            (2 * (n + 1) - 1) * d + d := by
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
          · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hQ0 hpy)
          · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hQ1 hpx)
        have hsum := Nat.add_le_add hpy hsub
        have hgoal : d + ((2 * (n + 1) - 1) * d + d) = (2 * (n + 2) - 1) * d := by
          have : 2 * (n + 2) - 1 = (2 * (n + 1) - 1) + 2 := by omega
          rw [this, Nat.add_mul]
          ring
        linarith
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have hleft : (MvPolynomial.C ((2 * (n + 1) - 1 : ℕ) : ℝ) * derivPoly p (n + 1)).totalDegree ≤
            (2 * (n + 1) - 1) * d := by
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact hQ
        have hright : (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 p) * MvPolynomial.pderiv 1 p -
            MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 p) * MvPolynomial.pderiv 0 p).totalDegree ≤
            d + d := by
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
          · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hpy0 hpy)
          · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hpy1 hpx)
        have hsum := Nat.add_le_add hleft hright
        have hgoal : (2 * (n + 1) - 1) * d + (d + d) = (2 * (n + 2) - 1) * d := by
          have : 2 * (n + 2) - 1 = (2 * (n + 1) - 1) + 2 := by omega
          rw [this, Nat.add_mul]
          ring
        linarith

private lemma totalDegree_derivPolySwap_le (p : PlanePolynomial) (d : ℕ) (hd : p.totalDegree ≤ d)
    (k : ℕ) (hk : 1 ≤ k) :
    (derivPolySwap p k).totalDegree ≤ (2 * k - 1) * d := by
  rw [derivPolySwap, swapPoly_totalDegree]
  exact totalDegree_derivPoly_le (swapPoly p) d (by rw [swapPoly_totalDegree]; exact hd) k hk

private lemma contDiff_eval_planePoly (q : PlanePolynomial) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Point => MvPolynomial.eval z q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Point => a))
  | add p₁ p₂ h₁ h₂ =>
    simpa [map_add] using h₁.add h₂
  | mul_X p₁ j h₁ =>
    simpa [map_mul, MvPolynomial.eval_X] using h₁.mul (contDiff_apply ℝ ℝ j)

private lemma hasDerivAt_eval_curve (q : PlanePolynomial) {f : ℝ → ℝ} {x f' : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => MvPolynomial.eval ![t, f t] q)
      (MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 q) +
        MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 q) * f') x := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.pderiv_C] using hasDerivAt_const x a
  | add p₁ p₂ h₁ h₂ =>
    have hfun : (fun t => MvPolynomial.eval ![t, f t] (p₁ + p₂)) =
        (fun t => MvPolynomial.eval ![t, f t] p₁ + MvPolynomial.eval ![t, f t] p₂) := by
      ext t; simp [map_add]
    have hder : MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 (p₁ + p₂)) +
        MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 (p₁ + p₂)) * f' =
        (MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 p₁) +
          MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p₁) * f') +
        (MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 p₂) +
          MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p₂) * f') := by
      simp only [map_add]; ring
    rw [hfun, hder]
    exact h₁.fun_add h₂
  | mul_X p₁ j h₁ =>
    fin_cases j
    · change HasDerivAt (fun t => MvPolynomial.eval ![t, f t] (p₁ * MvPolynomial.X 0))
        (MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 (p₁ * MvPolynomial.X 0)) +
          MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 (p₁ * MvPolynomial.X 0)) * f') x
      have hfun : (fun t => MvPolynomial.eval ![t, f t] (p₁ * MvPolynomial.X 0)) =
          (fun t => MvPolynomial.eval ![t, f t] p₁ * t) := by
        ext t; simp [map_mul, MvPolynomial.eval_X]
      have hder : MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 (p₁ * MvPolynomial.X 0)) +
          MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 (p₁ * MvPolynomial.X 0)) * f' =
          (MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 p₁) +
            MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p₁) * f') * x +
          MvPolynomial.eval ![x, f x] p₁ * 1 := by
        simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul,
          map_add, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero]
        norm_num
        ring
      rw [hfun, hder]
      exact h₁.fun_mul (hasDerivAt_id x)
    · change HasDerivAt (fun t => MvPolynomial.eval ![t, f t] (p₁ * MvPolynomial.X 1))
        (MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 (p₁ * MvPolynomial.X 1)) +
          MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 (p₁ * MvPolynomial.X 1)) * f') x
      have hfun : (fun t => MvPolynomial.eval ![t, f t] (p₁ * MvPolynomial.X 1)) =
          (fun t => MvPolynomial.eval ![t, f t] p₁ * f t) := by
        ext t; simp [map_mul, MvPolynomial.eval_X]
      have hder : MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 (p₁ * MvPolynomial.X 1)) +
          MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 (p₁ * MvPolynomial.X 1)) * f' =
          (MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 p₁) +
            MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p₁) * f') * f x +
          MvPolynomial.eval ![x, f x] p₁ * f' := by
        simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul,
          map_add, map_mul, MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
        ring
      rw [hfun, hder]
      exact h₁.fun_mul hf

private lemma hasDerivAt_eval_curve_on_branch {p q : PlanePolynomial} {f : ℝ → ℝ} {x : ℝ}
    (hf : HasDerivAt f
      (-MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 p) /
        MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p)) x)
    (hpy : MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p) ≠ 0) :
    HasDerivAt (fun t => MvPolynomial.eval ![t, f t] q)
      (MvPolynomial.eval ![x, f x]
        (MvPolynomial.pderiv 0 q * MvPolynomial.pderiv 1 p -
          MvPolynomial.pderiv 1 q * MvPolynomial.pderiv 0 p) /
        MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p)) x := by
  have h := hasDerivAt_eval_curve q hf
  convert h using 1
  simp only [map_sub, map_mul]
  field_simp [hpy]
  ring

private lemma iteratedDeriv_eq_derivPoly {p : PlanePolynomial} {a b : ℝ} {f : ℝ → ℝ} {n : ℕ}
    (_hcd : ContDiffOn ℝ n f (Set.Ioo a b))
    (hderiv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt f
        (-MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 p) /
          MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p)) x)
    (hpy : ∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p) ≠ 0) :
    ∀ k, 1 ≤ k → k ≤ n → ∀ x ∈ Set.Ioo a b,
      iteratedDeriv k f x =
        MvPolynomial.eval ![x, f x] (derivPoly p k) /
          (MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p)) ^ (2 * k - 1) := by
  intro k hk hkn
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro x hx
      rw [iteratedDeriv_one, (hderiv x hx).deriv]
      simp [derivPoly]
    | succ l =>
      intro x hx
      have hprev : Set.EqOn (iteratedDeriv (l + 1) f)
          (fun t => MvPolynomial.eval ![t, f t] (derivPoly p (l + 1)) /
            (MvPolynomial.eval ![t, f t] (MvPolynomial.pderiv 1 p)) ^ (2 * (l + 1) - 1))
          (Set.Ioo a b) :=
        fun t ht => ih (by omega) (by omega) t ht
      have hfeq : iteratedDeriv (l + 1) f =ᶠ[nhds x]
          (fun t => MvPolynomial.eval ![t, f t] (derivPoly p (l + 1)) /
            (MvPolynomial.eval ![t, f t] (MvPolynomial.pderiv 1 p)) ^ (2 * (l + 1) - 1)) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo a b, isOpen_Ioo.mem_nhds hx, hprev⟩
      rw [iteratedDeriv_succ, hfeq.deriv_eq]
      have hN := hasDerivAt_eval_curve_on_branch (q := derivPoly p (l + 1)) (hderiv x hx) (hpy x hx)
      have hD := hasDerivAt_eval_curve_on_branch (q := MvPolynomial.pderiv 1 p)
        (hderiv x hx) (hpy x hx)
      have hDpow := hD.fun_pow (2 * (l + 1) - 1)
      have hDne : (MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p)) ^ (2 * (l + 1) - 1) ≠ 0 :=
        pow_ne_zero _ (hpy x hx)
      have hquot := hN.fun_div hDpow hDne
      rw [hquot.deriv]
      set pyx := MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p)
      set Qx := MvPolynomial.eval ![x, f x] (derivPoly p (l + 1))
      set N' := MvPolynomial.eval ![x, f x]
        (MvPolynomial.pderiv 0 (derivPoly p (l + 1)) * MvPolynomial.pderiv 1 p -
          MvPolynomial.pderiv 1 (derivPoly p (l + 1)) * MvPolynomial.pderiv 0 p)
      set D' := MvPolynomial.eval ![x, f x]
        (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 p) * MvPolynomial.pderiv 1 p -
          MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 p) * MvPolynomial.pderiv 0 p)
      have hpyx0 : pyx ≠ 0 := hpy x hx
      have hnum : MvPolynomial.eval ![x, f x] (derivPoly p (l + 2)) =
          pyx * N' - ((2 * (l + 1) - 1 : ℕ) : ℝ) * Qx * D' := by
        simp [derivPoly, pyx, Qx, N', D']
      rw [hnum]
      have hexp1 : 2 * (l + 1) - 1 = 2 * l + 1 := by omega
      have hexp2 : 2 * (l + 2) - 1 = 2 * l + 3 := by omega
      rw [hexp1, hexp2]
      have hpow_sub : (2 * l + 1) - 1 = 2 * l := by omega
      rw [hpow_sub]
      field_simp [hpyx0]
      ring

/-! ### Section 4: 1D Yomdin-Gromov reparametrization lemma -/

private lemma hasDerivAt_iteratedDeriv_of_contDiffOn {n m : ℕ} {U : Set ℝ} {x : ℝ} {f : ℝ → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (n : ℕ) f U) (hx : x ∈ U) (hm : m < n) :
    HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x := by
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin m f U) U :=
    hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hm) hU.uniqueDiffOn
  have hd_at : DifferentiableAt ℝ (iteratedDerivWithin m f U) x :=
    (hdiff x hx).differentiableAt (hU.mem_nhds hx)
  have heq : iteratedDerivWithin m f U =ᶠ[nhds x] iteratedDeriv m f :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨U, hU.mem_nhds hx, fun y hy => iteratedDerivWithin_of_isOpen hU hy⟩
  have hd_f : DifferentiableAt ℝ (iteratedDeriv m f) x := hd_at.congr_of_eventuallyEq heq.symm
  rw [iteratedDeriv_succ]
  exact hd_f.hasDerivAt

private lemma continuousOn_iteratedDeriv_of_contDiffOn {n m : ℕ} {U : Set ℝ} {f : ℝ → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (n : ℕ) f U) (hm : m ≤ n) :
    ContinuousOn (iteratedDeriv m f) U := by
  have hc := hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hm) hU.uniqueDiffOn
  exact hc.congr (fun y hy => (iteratedDerivWithin_of_isOpen hU hy).symm)

private lemma contDiffOn_iteratedDeriv_of_contDiffOn {U : Set ℝ} {f : ℝ → ℝ}
    (hU : IsOpen U) : ∀ k m : ℕ, ContDiffOn ℝ ((m + k : ℕ) : ℕ) f U →
      ContDiffOn ℝ (m : ℕ) (iteratedDeriv k f) U := by
  intro k
  induction k with
  | zero =>
    intro m hf
    simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    intro m hf
    have hprev : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ) (iteratedDeriv k f) U := by
      apply ih (m + 1)
      have heq : m + 1 + k = m + (k + 1) := by omega
      rw [heq]
      exact hf
    have hsucc : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) (iteratedDeriv k f) U := by
      simpa [Nat.cast_add, Nat.cast_one] using hprev
    have hder := ((contDiffOn_succ_iff_deriv_of_isOpen hU).mp hsucc).2.2
    simpa [iteratedDeriv_succ] using hder

private lemma iteratedDeriv_comp_affine_on {f : ℝ → ℝ} {U V : Set ℝ} {c b : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hmap : ∀ t ∈ V, c * t + b ∈ U) :
    ∀ n : ℕ, ContDiffOn ℝ (n : ℕ) f U →
      ∀ t ∈ V, iteratedDeriv n (fun u => f (c * u + b)) t = c ^ n * iteratedDeriv n f (c * t + b) := by
  intro n
  induction n with
  | zero =>
    intro _ t _
    simp
  | succ n ih =>
    intro hf t ht
    have hfn : ContDiffOn ℝ (n : ℕ) f U := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hprev : Set.EqOn (iteratedDeriv n (fun u => f (c * u + b)))
        (fun u => c ^ n * iteratedDeriv n f (c * u + b)) V :=
      ih hfn
    have hfeq : iteratedDeriv n (fun u => f (c * u + b)) =ᶠ[nhds t]
        (fun u => c ^ n * iteratedDeriv n f (c * u + b)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV.mem_nhds ht, hprev⟩
    rw [iteratedDeriv_succ, hfeq.deriv_eq]
    have haff : HasDerivAt (fun u : ℝ => c * u + b) c t := by
      simpa using ((hasDerivAt_id t).const_mul c).add_const b
    have hder := hasDerivAt_iteratedDeriv_of_contDiffOn hU hf (hmap t ht) (Nat.lt_succ_self n)
    have hcomp := HasDerivAt.comp t hder haff
    change HasDerivAt (fun u => iteratedDeriv n f (c * u + b))
      (iteratedDeriv (n + 1) f (c * t + b) * c) t at hcomp
    have hmul : HasDerivAt (fun u => c ^ n * iteratedDeriv n f (c * u + b))
        (c ^ n * (iteratedDeriv (n + 1) f (c * t + b) * c)) t :=
      hcomp.const_mul (c ^ n)
    rw [hmul.deriv]
    ring

private def mvtConst : ℕ → ℝ
  | 0 => 1
  | k + 1 => 2 ^ (k + 1) * mvtConst k

private lemma mvtConst_pos (k : ℕ) : 0 < mvtConst k := by
  induction k with
  | zero => simp [mvtConst]
  | succ k ih =>
    simp only [mvtConst]
    positivity

private lemma mvt_symmetric_bound {r : ℕ} {L : ℝ} (_hL : 0 < L) {h : ℝ → ℝ}
    (hcd : ContDiffOn ℝ (r : ℕ) h (Set.Ioo 0 (2 * L)))
    (h1 : ∀ x ∈ Set.Ioo 0 (2 * L), |iteratedDeriv 1 h x| ≤ 1)
    (hmono : ∀ k, 2 ≤ k → k ≤ r →
      MonotoneOn (iteratedDeriv k h) (Set.Ioo 0 (2 * L)) ∨
        AntitoneOn (iteratedDeriv k h) (Set.Ioo 0 (2 * L))) :
    ∀ k, 1 ≤ k → k ≤ r → ∀ x ∈ Set.Ioo 0 (2 * L),
      |iteratedDeriv k h x| ≤ mvtConst k / (min x (2 * L - x)) ^ (k - 1) := by
  intro k hk hkr
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro x hx
      simp only [Nat.sub_self, pow_zero, div_one, mvtConst, mul_one]
      exact (h1 x hx).trans (by norm_num)
    | succ k =>
      intro x hx
      have hk1 : 1 ≤ k + 1 := by omega
      have hkr' : k + 1 ≤ r := by omega
      have hprev := ih hk1 hkr'
      set δ := min x (2 * L - x)
      have hδpos : 0 < δ := lt_min hx.1 (sub_pos.mpr hx.2)
      have hδx : δ ≤ x := min_le_left _ _
      have hδ2L : δ ≤ 2 * L - x := min_le_right _ _
      have hxL_mem : x - δ / 2 ∈ Set.Ioo 0 (2 * L) := ⟨by linarith, by linarith⟩
      have hxR_mem : x + δ / 2 ∈ Set.Ioo 0 (2 * L) := ⟨by linarith, by linarith⟩
      have hsubL : Set.Icc (x - δ / 2) x ⊆ Set.Ioo 0 (2 * L) := fun y hy =>
        ⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩
      have hsubR : Set.Icc x (x + δ / 2) ⊆ Set.Ioo 0 (2 * L) := fun y hy =>
        ⟨by linarith [hy.1, hx.1], by linarith [hy.2]⟩
      have hcont_k : ContinuousOn (iteratedDeriv (k + 1) h) (Set.Ioo 0 (2 * L)) :=
        continuousOn_iteratedDeriv_of_contDiffOn isOpen_Ioo hcd hkr'
      have hderiv_k : ∀ y ∈ Set.Ioo 0 (2 * L),
          HasDerivAt (iteratedDeriv (k + 1) h) (iteratedDeriv (k + 2) h y) y :=
        fun y hy => hasDerivAt_iteratedDeriv_of_contDiffOn isOpen_Ioo hcd hy (by omega)
      obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_hasDerivAt_eq_slope (iteratedDeriv (k + 1) h)
        (iteratedDeriv (k + 2) h) (by linarith : x - δ / 2 < x)
        (hcont_k.mono hsubL) (fun y hy => hderiv_k y (hsubL (Set.Ioo_subset_Icc_self hy)))
      obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_hasDerivAt_eq_slope (iteratedDeriv (k + 1) h)
        (iteratedDeriv (k + 2) h) (by linarith : x < x + δ / 2)
        (hcont_k.mono hsubR) (fun y hy => hderiv_k y (hsubR (Set.Ioo_subset_Icc_self hy)))
      have hd_half_pos : 0 < δ / 2 := half_pos hδpos
      have hmin_x : δ / 2 ≤ min x (2 * L - x) := by linarith
      have hmin_L : δ / 2 ≤ min (x - δ / 2) (2 * L - (x - δ / 2)) :=
        le_min (by linarith) (by linarith)
      have hmin_R : δ / 2 ≤ min (x + δ / 2) (2 * L - (x + δ / 2)) :=
        le_min (by linarith) (by linarith)
      have hbound_pt : ∀ y ∈ Set.Ioo 0 (2 * L), δ / 2 ≤ min y (2 * L - y) →
          |iteratedDeriv (k + 1) h y| ≤ mvtConst (k + 1) / (δ / 2) ^ k := by
        intro y hy hmy
        have hpy := hprev y hy
        simp only [Nat.add_sub_cancel] at hpy
        exact hpy.trans (div_le_div_of_nonneg_left (mvtConst_pos _).le (pow_pos hd_half_pos k)
          (pow_le_pow_left₀ hd_half_pos.le hmy k))
      have hbx := hbound_pt x hx hmin_x
      have hbL := hbound_pt (x - δ / 2) hxL_mem hmin_L
      have hbR := hbound_pt (x + δ / 2) hxR_mem hmin_R
      have hC_eq : (2 * (mvtConst (k + 1) / (δ / 2) ^ k)) / (δ / 2) =
          mvtConst (k + 2) / δ ^ (k + 1) := by
        simp only [mvtConst, div_pow]
        have hδ0 : δ ≠ 0 := hδpos.ne'
        field_simp [hδ0]
        ring
      have hξ₁_bd : |iteratedDeriv (k + 2) h ξ₁| ≤ mvtConst (k + 2) / δ ^ (k + 1) := by
        rw [hξ₁_eq, show x - (x - δ / 2) = δ / 2 by ring, abs_div, abs_of_pos hd_half_pos]
        calc
          |iteratedDeriv (k + 1) h x - iteratedDeriv (k + 1) h (x - δ / 2)| / (δ / 2)
              ≤ (|iteratedDeriv (k + 1) h x| + |iteratedDeriv (k + 1) h (x - δ / 2)|) / (δ / 2) := by
            gcongr; exact abs_sub _ _
          _ ≤ (mvtConst (k + 1) / (δ / 2) ^ k + mvtConst (k + 1) / (δ / 2) ^ k) / (δ / 2) := by
            gcongr
          _ = (2 * (mvtConst (k + 1) / (δ / 2) ^ k)) / (δ / 2) := by ring
          _ = mvtConst (k + 2) / δ ^ (k + 1) := hC_eq
      have hξ₂_bd : |iteratedDeriv (k + 2) h ξ₂| ≤ mvtConst (k + 2) / δ ^ (k + 1) := by
        rw [hξ₂_eq, show x + δ / 2 - x = δ / 2 by ring, abs_div, abs_of_pos hd_half_pos]
        calc
          |iteratedDeriv (k + 1) h (x + δ / 2) - iteratedDeriv (k + 1) h x| / (δ / 2)
              ≤ (|iteratedDeriv (k + 1) h (x + δ / 2)| + |iteratedDeriv (k + 1) h x|) / (δ / 2) := by
            gcongr; exact abs_sub _ _
          _ ≤ (mvtConst (k + 1) / (δ / 2) ^ k + mvtConst (k + 1) / (δ / 2) ^ k) / (δ / 2) := by
            gcongr
          _ = (2 * (mvtConst (k + 1) / (δ / 2) ^ k)) / (δ / 2) := by ring
          _ = mvtConst (k + 2) / δ ^ (k + 1) := hC_eq
      have hξ₁_in : ξ₁ ∈ Set.Ioo 0 (2 * L) := hsubL (Set.Ioo_subset_Icc_self hξ₁_mem)
      have hξ₂_in : ξ₂ ∈ Set.Ioo 0 (2 * L) := hsubR (Set.Ioo_subset_Icc_self hξ₂_mem)
      have hle1 : ξ₁ ≤ x := hξ₁_mem.2.le
      have hle2 : x ≤ ξ₂ := hξ₂_mem.1.le
      simp only [Nat.add_sub_cancel]
      rcases hmono (k + 2) (by omega) hkr with hinc | hdec
      · have hlo := hinc hξ₁_in hx hle1
        have hhi := hinc hx hξ₂_in hle2
        rw [abs_le] at hξ₁_bd hξ₂_bd ⊢
        exact ⟨by linarith, by linarith⟩
      · have hhi := hdec hξ₁_in hx hle1
        have hlo := hdec hx hξ₂_in hle2
        rw [abs_le] at hξ₁_bd hξ₂_bd ⊢
        exact ⟨by linarith, by linarith⟩

private lemma mvt_left_half_bound {r : ℕ} {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (hcd : ContDiffOn ℝ (r : ℕ) h (Set.Ioo 0 (2 * L)))
    (h1 : ∀ x ∈ Set.Ioo 0 (2 * L), |iteratedDeriv 1 h x| ≤ 1)
    (hmono : ∀ k, 2 ≤ k → k ≤ r →
      MonotoneOn (iteratedDeriv k h) (Set.Ioo 0 (2 * L)) ∨
        AntitoneOn (iteratedDeriv k h) (Set.Ioo 0 (2 * L)))
    {k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) {x : ℝ} (hx0 : 0 < x) (hxL : x ≤ L) :
    |iteratedDeriv k h x| ≤ mvtConst k / x ^ (k - 1) := by
  have hx_mem : x ∈ Set.Ioo 0 (2 * L) := ⟨hx0, by linarith⟩
  have hmin : min x (2 * L - x) = x := min_eq_left (by linarith)
  simpa [hmin] using mvt_symmetric_bound hL hcd h1 hmono k hk hkr x hx_mem

private def ygBound (r : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, k, _ => mvtConst k
  | m + 1, k, e => (e : ℝ) * ygBound r m k (e - 1) + (r : ℝ) * ygBound r m (k + 1) (e + r - 1)

private lemma ygBound_nonneg (r : ℕ) : ∀ m k e : ℕ, 0 ≤ ygBound r m k e := by
  intro m
  induction m with
  | zero =>
    intro k e
    exact (mvtConst_pos k).le
  | succ m ih =>
    intro k e
    simp only [ygBound]
    have h1 := ih k (e - 1)
    have h2 := ih (k + 1) (e + r - 1)
    positivity

private noncomputable def ygAux (r : ℕ) (L : ℝ) (h : ℝ → ℝ) (k e : ℕ) (u : ℝ) : ℝ :=
  L ^ (k - 1) * u ^ e * iteratedDeriv k h (L * u ^ r)

private lemma contDiffOn_ygAux {r : ℕ} (hr : 1 ≤ r) {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (hcd : ContDiffOn ℝ (r : ℕ) h (Set.Ioo 0 (2 * L)))
    {k e m : ℕ} (hkm : k + m ≤ r) :
    ContDiffOn ℝ (m : ℕ) (ygAux r L h k e) (Set.Ioo 0 1) := by
  have hpow_cd : ContDiffOn ℝ (m : ℕ) (fun u : ℝ => L * u ^ r) (Set.Ioo 0 1) :=
    contDiffOn_const.mul (contDiffOn_id.pow r)
  have hmaps : Set.MapsTo (fun u : ℝ => L * u ^ r) (Set.Ioo 0 1) (Set.Ioo 0 (2 * L)) := by
    intro u hu
    have hup : 0 < u ^ r := pow_pos hu.1 r
    have hu1 : u ^ r < 1 := pow_lt_one₀ hu.1.le hu.2 (by omega)
    exact ⟨by positivity, by nlinarith⟩
  have hder_cd : ContDiffOn ℝ (m : ℕ) (iteratedDeriv k h) (Set.Ioo 0 (2 * L)) := by
    apply contDiffOn_iteratedDeriv_of_contDiffOn isOpen_Ioo k m
    exact hcd.of_le (by exact_mod_cast (show m + k ≤ r by omega))
  have hcomp : ContDiffOn ℝ (m : ℕ) (fun u => iteratedDeriv k h (L * u ^ r)) (Set.Ioo 0 1) :=
    hder_cd.comp hpow_cd hmaps
  have hpre : ContDiffOn ℝ (m : ℕ) (fun u : ℝ => L ^ (k - 1) * u ^ e) (Set.Ioo 0 1) :=
    contDiffOn_const.mul (contDiffOn_id.pow e)
  exact hpre.mul hcomp

private lemma hasDerivAt_ygAux {r : ℕ} (hr : 1 ≤ r) {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (hcd : ContDiffOn ℝ (r : ℕ) h (Set.Ioo 0 (2 * L)))
    {k e : ℕ} (hk : 1 ≤ k) (hkr : k + 1 ≤ r) (he : 1 ≤ e) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (ygAux r L h k e)
      ((e : ℝ) * ygAux r L h k (e - 1) u + (r : ℝ) * ygAux r L h (k + 1) (e + r - 1) u) u := by
  have hup : 0 < u ^ r := pow_pos hu.1 r
  have hu1 : u ^ r < 1 := pow_lt_one₀ hu.1.le hu.2 (by omega)
  have hLu_mem : L * u ^ r ∈ Set.Ioo 0 (2 * L) := ⟨by positivity, by nlinarith⟩
  have hpre : HasDerivAt (fun t : ℝ => L ^ (k - 1) * t ^ e)
      (L ^ (k - 1) * ((e : ℝ) * u ^ (e - 1))) u := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ e) ((e : ℝ) * u ^ (e - 1)) u := by
      simpa using (hasDerivAt_pow e u)
    exact h1.const_mul (L ^ (k - 1))
  have hinner : HasDerivAt (fun t : ℝ => L * t ^ r) (L * ((r : ℝ) * u ^ (r - 1))) u := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ r) ((r : ℝ) * u ^ (r - 1)) u := by
      simpa using (hasDerivAt_pow r u)
    exact h1.const_mul L
  have houter := hasDerivAt_iteratedDeriv_of_contDiffOn isOpen_Ioo hcd hLu_mem (by omega : k < r)
  have hcomp := HasDerivAt.comp u houter hinner
  change HasDerivAt (fun t : ℝ => iteratedDeriv k h (L * t ^ r))
    (iteratedDeriv (k + 1) h (L * u ^ r) * (L * ((r : ℝ) * u ^ (r - 1)))) u at hcomp
  have hmul := hpre.fun_mul hcomp
  have hval : (e : ℝ) * ygAux r L h k (e - 1) u +
      (r : ℝ) * ygAux r L h (k + 1) (e + r - 1) u =
      L ^ (k - 1) * ((e : ℝ) * u ^ (e - 1)) * iteratedDeriv k h (L * u ^ r) +
        L ^ (k - 1) * u ^ e * (iteratedDeriv (k + 1) h (L * u ^ r) * (L * ((r : ℝ) * u ^ (r - 1)))) := by
    simp only [ygAux, Nat.add_sub_cancel]
    have hLk : L ^ (k - 1) * L = L ^ k := by
      have : k = (k - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
    have hu_pow : u ^ e * u ^ (r - 1) = u ^ (e + r - 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      (e : ℝ) * (L ^ (k - 1) * u ^ (e - 1) * iteratedDeriv k h (L * u ^ r)) +
          (r : ℝ) * (L ^ k * u ^ (e + r - 1) * iteratedDeriv (k + 1) h (L * u ^ r))
          = (e : ℝ) * (L ^ (k - 1) * u ^ (e - 1) * iteratedDeriv k h (L * u ^ r)) +
              (r : ℝ) * ((L ^ (k - 1) * L) * (u ^ e * u ^ (r - 1)) * iteratedDeriv (k + 1) h (L * u ^ r)) := by
            rw [hLk, hu_pow]
      _ = L ^ (k - 1) * ((e : ℝ) * u ^ (e - 1)) * iteratedDeriv k h (L * u ^ r) +
            L ^ (k - 1) * u ^ e * (iteratedDeriv (k + 1) h (L * u ^ r) * (L * ((r : ℝ) * u ^ (r - 1)))) := by
          ring
  rw [hval]
  exact hmul

private lemma ygAux_iteratedDeriv_bound {r : ℕ} (hr : 1 ≤ r) {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (hcd : ContDiffOn ℝ (r : ℕ) h (Set.Ioo 0 (2 * L)))
    (h1 : ∀ x ∈ Set.Ioo 0 (2 * L), |iteratedDeriv 1 h x| ≤ 1)
    (hmono : ∀ k, 2 ≤ k → k ≤ r →
      MonotoneOn (iteratedDeriv k h) (Set.Ioo 0 (2 * L)) ∨
        AntitoneOn (iteratedDeriv k h) (Set.Ioo 0 (2 * L))) :
    ∀ m k e : ℕ, 1 ≤ k → k + m ≤ r → m + r * (k - 1) ≤ e →
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        |iteratedDeriv m (ygAux r L h k e) t| ≤ ygBound r m k e := by
  intro m
  induction m with
  | zero =>
    intro k e hk hkr he t ht
    simp only [iteratedDeriv_zero, ygAux, ygBound]
    have hup : 0 < t ^ r := pow_pos ht.1 r
    have hu1 : t ^ r ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
    have hLu0 : 0 < L * t ^ r := by positivity
    have hLuL : L * t ^ r ≤ L := by nlinarith
    have hbd := mvt_left_half_bound hL hcd h1 hmono hk (by omega) hLu0 hLuL
    have hpow_pos : 0 < L ^ (k - 1) * t ^ e := mul_pos (pow_pos hL _) (pow_pos ht.1 _)
    rw [abs_mul, abs_of_pos hpow_pos]
    have hden_eq : (L * t ^ r) ^ (k - 1) = L ^ (k - 1) * t ^ (r * (k - 1)) := by
      rw [mul_pow, pow_mul]
    have hLne : L ^ (k - 1) ≠ 0 := (pow_pos hL _).ne'
    have hte_eq : t ^ e = t ^ (r * (k - 1)) * t ^ (e - r * (k - 1)) := by
      rw [← pow_add]; congr 1; omega
    have htnz : t ^ (r * (k - 1)) ≠ 0 := (pow_pos ht.1 _).ne'
    have hrem : t ^ (e - r * (k - 1)) ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
    calc
      L ^ (k - 1) * t ^ e * |iteratedDeriv k h (L * t ^ r)|
          ≤ L ^ (k - 1) * t ^ e * (mvtConst k / (L * t ^ r) ^ (k - 1)) := by gcongr
      _ = mvtConst k * t ^ (e - r * (k - 1)) := by
        rw [hden_eq, hte_eq]
        field_simp [hLne, htnz]
      _ ≤ mvtConst k * 1 := by
        have := mvtConst_pos k
        nlinarith
      _ = mvtConst k := mul_one _
  | succ m ih =>
    intro k e hk hkm he t ht
    have hder_eq : Set.EqOn (deriv (ygAux r L h k e))
        (fun u => (e : ℝ) * ygAux r L h k (e - 1) u +
          (r : ℝ) * ygAux r L h (k + 1) (e + r - 1) u) (Set.Ioo 0 1) := fun u hu =>
      (hasDerivAt_ygAux hr hL hcd hk (by omega) (by omega) hu).deriv
    have hfeq : deriv (ygAux r L h k e) =ᶠ[nhds t]
        (fun u => (e : ℝ) * ygAux r L h k (e - 1) u +
          (r : ℝ) * ygAux r L h (k + 1) (e + r - 1) u) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo 0 1, isOpen_Ioo.mem_nhds ht, hder_eq⟩
    rw [iteratedDeriv_succ', hfeq.iteratedDeriv_eq m]
    have hcd1 : ContDiffAt ℝ (m : ℕ) (fun u => (e : ℝ) * ygAux r L h k (e - 1) u) t :=
      (contDiffOn_const.mul (contDiffOn_ygAux hr hL hcd (by omega : k + m ≤ r))).contDiffAt
        (isOpen_Ioo.mem_nhds ht)
    have hcd2 : ContDiffAt ℝ (m : ℕ) (fun u => (r : ℝ) * ygAux r L h (k + 1) (e + r - 1) u) t :=
      (contDiffOn_const.mul (contDiffOn_ygAux hr hL hcd (by omega : (k + 1) + m ≤ r))).contDiffAt
        (isOpen_Ioo.mem_nhds ht)
    have hadd : iteratedDeriv m
        (fun u => (e : ℝ) * ygAux r L h k (e - 1) u +
          (r : ℝ) * ygAux r L h (k + 1) (e + r - 1) u) t =
        iteratedDeriv m (fun u => (e : ℝ) * ygAux r L h k (e - 1) u) t +
          iteratedDeriv m (fun u => (r : ℝ) * ygAux r L h (k + 1) (e + r - 1) u) t :=
      iteratedDeriv_add hcd1 hcd2
    rw [hadd, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    have hih1 := ih k (e - 1) hk (by omega) (by omega) t ht
    have he2 : m + r * (k + 1 - 1) ≤ e + r - 1 := by
      have h1' : k + 1 - 1 = k := by omega
      have h2' : r * k = r * (k - 1) + r := by
        have hk' : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk', Nat.mul_add, Nat.mul_one]
      rw [h1', h2']
      omega
    have hih2 := ih (k + 1) (e + r - 1) (by omega) (by omega) he2 t ht
    simp only [ygBound]
    calc
      |(e : ℝ) * iteratedDeriv m (ygAux r L h k (e - 1)) t +
          (r : ℝ) * iteratedDeriv m (ygAux r L h (k + 1) (e + r - 1)) t|
          ≤ |(e : ℝ) * iteratedDeriv m (ygAux r L h k (e - 1)) t| +
              |(r : ℝ) * iteratedDeriv m (ygAux r L h (k + 1) (e + r - 1)) t| := abs_add_le _ _
      _ = (e : ℝ) * |iteratedDeriv m (ygAux r L h k (e - 1)) t| +
            (r : ℝ) * |iteratedDeriv m (ygAux r L h (k + 1) (e + r - 1)) t| := by
        have he_abs : |(e : ℝ)| = (e : ℝ) := abs_of_nonneg (Nat.cast_nonneg e)
        have hr_abs : |(r : ℝ)| = (r : ℝ) := abs_of_nonneg (Nat.cast_nonneg r)
        rw [abs_mul, abs_mul, he_abs, hr_abs]
      _ ≤ (e : ℝ) * ygBound r m k (e - 1) + (r : ℝ) * ygBound r m (k + 1) (e + r - 1) := by
        gcongr

private noncomputable def ygScale (r : ℕ) : ℕ :=
  max 1 (Nat.ceil (max (r.factorial : ℝ)
    (∑ j ∈ Finset.Icc 1 r, (r : ℝ) * ygBound r (j - 1) 1 (r - 1))))

private lemma ygScale_pos (r : ℕ) : 1 ≤ ygScale r := le_max_left _ _

private lemma factorial_le_ygScale (r : ℕ) : (r.factorial : ℝ) ≤ (ygScale r : ℝ) := by
  have h1 : (r.factorial : ℝ) ≤ max (r.factorial : ℝ)
      (∑ j ∈ Finset.Icc 1 r, (r : ℝ) * ygBound r (j - 1) 1 (r - 1)) := le_max_left _ _
  have h2 : max (r.factorial : ℝ)
      (∑ j ∈ Finset.Icc 1 r, (r : ℝ) * ygBound r (j - 1) 1 (r - 1)) ≤
      (Nat.ceil (max (r.factorial : ℝ)
        (∑ j ∈ Finset.Icc 1 r, (r : ℝ) * ygBound r (j - 1) 1 (r - 1))) : ℝ) := Nat.le_ceil _
  have h3 : (Nat.ceil (max (r.factorial : ℝ)
      (∑ j ∈ Finset.Icc 1 r, (r : ℝ) * ygBound r (j - 1) 1 (r - 1))) : ℝ) ≤ (ygScale r : ℝ) := by
    exact_mod_cast le_max_right 1 _
  exact h1.trans (h2.trans h3)

private lemma ygBound_term_le_ygScale (r j : ℕ) (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    (r : ℝ) * ygBound r (j - 1) 1 (r - 1) ≤ (ygScale r : ℝ) := by
  have hmem : j ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨hj1, hjr⟩
  have hsum : (r : ℝ) * ygBound r (j - 1) 1 (r - 1) ≤
      ∑ i ∈ Finset.Icc 1 r, (r : ℝ) * ygBound r (i - 1) 1 (r - 1) :=
    Finset.single_le_sum (f := fun i => (r : ℝ) * ygBound r (i - 1) 1 (r - 1))
      (fun i _ => mul_nonneg (Nat.cast_nonneg r) (ygBound_nonneg r (i - 1) 1 (r - 1))) hmem
  have h1 := hsum.trans (le_max_right (r.factorial : ℝ) _)
  have h2 := h1.trans (Nat.le_ceil _)
  have h3 : (Nat.ceil (max (r.factorial : ℝ)
      (∑ i ∈ Finset.Icc 1 r, (r : ℝ) * ygBound r (i - 1) 1 (r - 1))) : ℝ) ≤ (ygScale r : ℝ) := by
    exact_mod_cast le_max_right 1 _
  exact h2.trans h3

private lemma iteratedDeriv_pow_bound {r j : ℕ} (_hj1 : 1 ≤ j) (hjr : j ≤ r)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    |iteratedDeriv j (fun u : ℝ => u ^ r) t| ≤ (r.factorial : ℝ) := by
  rw [iteratedDeriv_pow]
  have hnonneg : 0 ≤ (Nat.descFactorial r j : ℝ) * t ^ (r - j) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1.le _)
  rw [abs_of_nonneg hnonneg]
  have hdesc_nat : Nat.descFactorial r j ≤ r.factorial := by
    have hmul := Nat.factorial_mul_descFactorial hjr
    calc
      Nat.descFactorial r j ≤ (r - j).factorial * Nat.descFactorial r j :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ = r.factorial := hmul
  have hdesc : (Nat.descFactorial r j : ℝ) ≤ (r.factorial : ℝ) := by
    exact_mod_cast hdesc_nat
  have htpow : t ^ (r - j) ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
  calc
    (Nat.descFactorial r j : ℝ) * t ^ (r - j) ≤ (r.factorial : ℝ) * 1 := by
      exact mul_le_mul hdesc htpow (pow_nonneg ht.1.le _) (Nat.cast_nonneg _)
    _ = (r.factorial : ℝ) := mul_one _

private lemma isGoodCover_of_bounded_chart {r N : ℕ} (hN : 1 ≤ N) {φ : ℝ → Point}
    (hsq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ t ∈ square 0 1)
    (hcd : ContDiffOn ℝ r φ (Set.Ioo 0 1))
    (hbd : ∀ j, 1 ≤ j → j ≤ r → ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin 2,
      |iteratedDeriv j (fun u => φ u a) t| ≤ (N : ℝ)) :
    IsGoodCover r (φ '' Set.Ioo 0 1) (2 * N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  let subChart : Fin N → ℝ → Point := fun q u => φ ((1 / (N : ℝ)) * u + (q.1 : ℝ) / (N : ℝ))
  let midPt : Fin (N - 1) → Point := fun q => φ (((q.1 + 1 : ℕ) : ℝ) / (N : ℝ))
  have hsub_maps : ∀ (q : Fin N), ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (1 / (N : ℝ)) * t + (q.1 : ℝ) / (N : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro q t ht
    have hq0 : (0 : ℝ) ≤ q.1 := Nat.cast_nonneg _
    have hq1 : (q.1 : ℝ) + 1 ≤ N := by exact_mod_cast q.2
    constructor
    · have : (1 / (N : ℝ)) * t + (q.1 : ℝ) / (N : ℝ) = (t + q.1) / N := by ring
      rw [this]
      exact div_pos (by linarith [ht.1]) hNpos
    · have : (1 / (N : ℝ)) * t + (q.1 : ℝ) / (N : ℝ) = (t + q.1) / N := by ring
      rw [this, div_lt_one hNpos]
      linarith [ht.2]
  have hmid_mem : ∀ q : Fin (N - 1), (((q.1 + 1 : ℕ) : ℝ) / (N : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro q
    have hqpos : (0 : ℝ) < ((q.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q.1
    have hqlt : ((q.1 + 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : q.1 + 1 < N)
    exact ⟨div_pos hqpos hNpos, (div_lt_one hNpos).mpr hqlt⟩
  have hpart : φ '' Set.Ioo 0 1 =
      (⋃ q : Fin N, subChart q '' Set.Ioo 0 1) ∪
        (⋃ q : Fin (N - 1), ({midPt q} : Set Point)) := by
    ext y
    simp only [Set.mem_image, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff, subChart, midPt]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hNs_pos : 0 < (N : ℝ) * s := mul_pos hNpos hs.1
      have hNs_lt : (N : ℝ) * s < (N : ℝ) := by nlinarith [hs.2]
      let q : ℕ := Nat.floor ((N : ℝ) * s)
      have hq_le : (q : ℝ) ≤ (N : ℝ) * s := Nat.floor_le hNs_pos.le
      have hq_lt : (N : ℝ) * s < (q : ℝ) + 1 := Nat.lt_floor_add_one _
      have hq_ltN : q < N := by
        have : (q : ℝ) < (N : ℝ) := hq_le.trans_lt hNs_lt
        exact_mod_cast this
      rcases eq_or_lt_of_le hq_le with heq | hlt
      · right
        have hq_pos : 1 ≤ q := by
          by_contra h0
          have hq0 : q = 0 := by omega
          rw [hq0, Nat.cast_zero] at heq
          linarith
        refine ⟨⟨q - 1, by omega⟩, ?_⟩
        congr 1
        have hq1 : q - 1 + 1 = q := by omega
        rw [hq1, heq, mul_div_cancel_left₀ _ hNne]
      · left
        refine ⟨⟨q, hq_ltN⟩, (N : ℝ) * s - (q : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
        congr 1
        field_simp [hNne]
        ring
    · rintro (⟨q, u, hu, rfl⟩ | ⟨q, rfl⟩)
      · exact ⟨(1 / (N : ℝ)) * u + (q.1 : ℝ) / (N : ℝ), hsub_maps q u hu, rfl⟩
      · exact ⟨((q.1 + 1 : ℕ) : ℝ) / (N : ℝ), hmid_mem q, rfl⟩
  rw [hpart]
  have hcov_sub : IsGoodCover r (⋃ q : Fin N, subChart q '' Set.Ioo 0 1) N := by
    refine ⟨N, subChart, le_rfl, rfl, fun q => ?_⟩
    have haff_cd : ContDiffOn ℝ r (fun u : ℝ => (1 / (N : ℝ)) * u + (q.1 : ℝ) / (N : ℝ))
        (Set.Ioo 0 1) :=
      (contDiffOn_const.mul contDiffOn_id).add contDiffOn_const
    refine ⟨hcd.comp haff_cd (hsub_maps q), fun j hj t ht a => ?_⟩
    cases j with
    | zero =>
      simp only [iteratedDeriv_zero, subChart]
      have ha := (hsq _ (hsub_maps q t ht)) a
      simp only [Pi.zero_apply, zero_add] at ha
      rw [abs_of_nonneg ha.1]
      exact ha.2
    | succ k =>
      have hcoord_cd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ) (fun u => φ u a) (Set.Ioo 0 1) :=
        ((contDiffOn_pi.mp hcd) a).of_le (by exact_mod_cast hj)
      have hscale := iteratedDeriv_comp_affine_on isOpen_Ioo isOpen_Ioo (hsub_maps q)
        (k + 1) hcoord_cd t ht
      change |iteratedDeriv (k + 1) (fun u => φ ((1 / (N : ℝ)) * u + (q.1 : ℝ) / (N : ℝ)) a) t| ≤ 1
      rw [hscale, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / (N : ℝ)) ^ (k + 1))]
      have hbd_k := hbd (k + 1) (by omega) hj _ (hsub_maps q t ht) a
      have hpow_le : (1 / (N : ℝ)) ^ (k + 1) ≤ 1 / (N : ℝ) := by
        rw [pow_succ']
        have hle1 : (1 / (N : ℝ)) ^ k ≤ 1 := by
          apply pow_le_one₀ (by positivity)
          rw [div_le_one hNpos]
          exact_mod_cast hN
        have hpos1 : 0 ≤ 1 / (N : ℝ) := by positivity
        nlinarith
      calc
        (1 / (N : ℝ)) ^ (k + 1) * |iteratedDeriv (k + 1) (fun u => φ u a)
            ((1 / (N : ℝ)) * t + (q.1 : ℝ) / (N : ℝ))|
            ≤ (1 / (N : ℝ)) ^ (k + 1) * (N : ℝ) := by gcongr
        _ ≤ (1 / (N : ℝ)) * (N : ℝ) := by gcongr
        _ = 1 := one_div_mul_cancel hNne
  have hcov_mid : IsGoodCover r (⋃ q : Fin (N - 1), ({midPt q} : Set Point)) (N - 1) := by
    have heq : (⋃ q : Fin (N - 1), ({midPt q} : Set Point)) =
        ⋃ q ∈ (Finset.univ : Finset (Fin (N - 1))), ({midPt q} : Set Point) := by
      ext x; simp
    rw [heq]
    have h := isGoodCover_biUnion_finset (r := r) (Finset.univ : Finset (Fin (N - 1)))
      (fun q => ({midPt q} : Set Point)) (fun _ => 1)
      (fun q _ => isGoodCover_singleton (r := r) (hsq _ (hmid_mem q)))
    simpa using h
  exact isGoodCover_mono (isGoodCover_union hcov_sub hcov_mid) (by omega)

private lemma isGoodCover_half_branch {r : ℕ} (hr : 1 ≤ r) {a₀ sgn L : ℝ}
    (hL : 0 < L) (hL1 : L ≤ 1) (hsgn : sgn = 1 ∨ sgn = -1)
    {h : ℝ → ℝ}
    (hx_sq : ∀ x ∈ Set.Ioo 0 L, 0 ≤ a₀ + sgn * x ∧ a₀ + sgn * x ≤ 1)
    (hy_sq : ∀ x ∈ Set.Ioo 0 L, 0 ≤ h x ∧ h x ≤ 1)
    (hcd : ContDiffOn ℝ (r : ℕ) h (Set.Ioo 0 (2 * L)))
    (h1 : ∀ x ∈ Set.Ioo 0 (2 * L), |iteratedDeriv 1 h x| ≤ 1)
    (hmono : ∀ k, 2 ≤ k → k ≤ r →
      MonotoneOn (iteratedDeriv k h) (Set.Ioo 0 (2 * L)) ∨
        AntitoneOn (iteratedDeriv k h) (Set.Ioo 0 (2 * L))) :
    IsGoodCover r ((fun x => ![a₀ + sgn * x, h x]) '' Set.Ioo 0 L) (2 * ygScale r) := by
  let φ : ℝ → Point := fun u => ![a₀ + sgn * (L * u ^ r), h (L * u ^ r)]
  have himg : (fun x => ![a₀ + sgn * x, h x]) '' Set.Ioo 0 L = φ '' Set.Ioo 0 1 := by
    ext z
    simp only [Set.mem_image, Set.mem_Ioo, φ]
    constructor
    · rintro ⟨x, ⟨hx0, hxL⟩, rfl⟩
      have hdiv0 : 0 < x / L := div_pos hx0 hL
      have hdiv1 : x / L < 1 := (div_lt_one hL).mpr hxL
      let u : ℝ := (x / L) ^ ((1 : ℝ) / (r : ℝ))
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hu0 : 0 < u := Real.rpow_pos_of_pos hdiv0 _
      have hu1 : u < 1 := Real.rpow_lt_one hdiv0.le hdiv1 (by positivity)
      have hur : u ^ r = x / L := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hdiv0.le]
        have h1' : (1 : ℝ) / (r : ℝ) * (r : ℝ) = 1 := one_div_mul_cancel hrpos.ne'
        rw [h1', Real.rpow_one]
      have hLur : L * u ^ r = x := by
        rw [hur, mul_div_cancel₀ _ hL.ne']
      exact ⟨u, ⟨hu0, hu1⟩, by rw [hLur]⟩
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      have hur0 : 0 < u ^ r := pow_pos hu0 r
      have hur1 : u ^ r < 1 := pow_lt_one₀ hu0.le hu1 (by omega)
      exact ⟨L * u ^ r, ⟨by positivity, by nlinarith⟩, rfl⟩
  rw [himg]
  apply isGoodCover_of_bounded_chart (ygScale_pos r)
  · intro t ht a
    have hur0 : 0 < t ^ r := pow_pos ht.1 r
    have hur1 : t ^ r < 1 := pow_lt_one₀ ht.1.le ht.2 (by omega)
    have hmem : L * t ^ r ∈ Set.Ioo 0 L := ⟨by positivity, by nlinarith⟩
    fin_cases a
    · simpa [φ] using hx_sq _ hmem
    · simpa [φ] using hy_sq _ hmem
  · rw [contDiffOn_pi]
    intro a
    fin_cases a
    · change ContDiffOn ℝ (r : ℕ) (fun u : ℝ => a₀ + sgn * (L * u ^ r)) (Set.Ioo 0 1)
      exact contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_const.mul (contDiffOn_id.pow r)))
    · change ContDiffOn ℝ (r : ℕ) (fun u : ℝ => h (L * u ^ r)) (Set.Ioo 0 1)
      have hpow_cd : ContDiffOn ℝ (r : ℕ) (fun u : ℝ => L * u ^ r) (Set.Ioo 0 1) :=
        contDiffOn_const.mul (contDiffOn_id.pow r)
      have hmaps : Set.MapsTo (fun u : ℝ => L * u ^ r) (Set.Ioo 0 1) (Set.Ioo 0 (2 * L)) := by
        intro u hu
        have hup : 0 < u ^ r := pow_pos hu.1 r
        have hu1 : u ^ r < 1 := pow_lt_one₀ hu.1.le hu.2 (by omega)
        exact ⟨by positivity, by nlinarith⟩
      exact hcd.comp hpow_cd hmaps
  · intro j hj1 hjr t ht a
    fin_cases a
    · change |iteratedDeriv j (fun u : ℝ => a₀ + sgn * (L * u ^ r)) t| ≤ (ygScale r : ℝ)
      have hfn : (fun u : ℝ => a₀ + sgn * (L * u ^ r)) =
          (fun u : ℝ => a₀ + (sgn * L) * u ^ r) := by ext u; ring
      rw [hfn, iteratedDeriv_const_add (by omega : 0 < j), iteratedDeriv_const_mul_field,
        abs_mul, abs_mul]
      have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> simp
      rw [hsgn_abs, one_mul, abs_of_pos hL]
      have hpow := iteratedDeriv_pow_bound hj1 hjr ht
      have hfac := factorial_le_ygScale r
      nlinarith [abs_nonneg (iteratedDeriv j (fun u : ℝ => u ^ r) t)]
    · change |iteratedDeriv j (fun u : ℝ => h (L * u ^ r)) t| ≤ (ygScale r : ℝ)
      have hder_eq : Set.EqOn (deriv (fun u : ℝ => h (L * u ^ r)))
          (fun u : ℝ => (r * L) * ygAux r L h 1 (r - 1) u) (Set.Ioo 0 1) := by
        intro u hu
        have hup : 0 < u ^ r := pow_pos hu.1 r
        have hu1 : u ^ r < 1 := pow_lt_one₀ hu.1.le hu.2 (by omega)
        have hLu_mem : L * u ^ r ∈ Set.Ioo 0 (2 * L) := ⟨by positivity, by nlinarith⟩
        have hinner : HasDerivAt (fun x : ℝ => L * x ^ r) (L * ((r : ℝ) * u ^ (r - 1))) u := by
          simpa using (hasDerivAt_pow r u).const_mul L
        have houter : HasDerivAt h (iteratedDeriv 1 h (L * u ^ r)) (L * u ^ r) := by
          have h0 := hasDerivAt_iteratedDeriv_of_contDiffOn isOpen_Ioo hcd hLu_mem (by omega : 0 < r)
          simpa [iteratedDeriv_zero] using h0
        have hcomp : HasDerivAt (fun x : ℝ => h (L * x ^ r))
            (iteratedDeriv 1 h (L * u ^ r) * (L * ((r : ℝ) * u ^ (r - 1)))) u :=
          HasDerivAt.comp u houter hinner
        rw [hcomp.deriv]
        simp only [ygAux, Nat.sub_self, pow_zero, one_mul]
        ring
      have hfeq : deriv (fun u : ℝ => h (L * u ^ r)) =ᶠ[nhds t]
          (fun u : ℝ => (r * L) * ygAux r L h 1 (r - 1) u) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo 0 1, isOpen_Ioo.mem_nhds ht, hder_eq⟩
      have hj_eq : j = (j - 1) + 1 := by omega
      rw [hj_eq, iteratedDeriv_succ', hfeq.iteratedDeriv_eq (j - 1), iteratedDeriv_const_mul_field,
        abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg r), abs_of_pos hL]
      have haux := ygAux_iteratedDeriv_bound hr hL hcd h1 hmono (j - 1) 1 (r - 1) le_rfl
        (by omega) (by omega) t ht
      have hscale := ygBound_term_le_ygScale r j hj1 hjr
      have hnn := ygBound_nonneg r (j - 1) 1 (r - 1)
      have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hstep1 : (r : ℝ) * L * |iteratedDeriv (j - 1) (ygAux r L h 1 (r - 1)) t| ≤
          (r : ℝ) * L * ygBound r (j - 1) 1 (r - 1) := by gcongr
      have hstep2 : (r : ℝ) * L * ygBound r (j - 1) 1 (r - 1) ≤
          (r : ℝ) * ygBound r (j - 1) 1 (r - 1) := by
        have hmul_nn : 0 ≤ (r : ℝ) * ygBound r (j - 1) 1 (r - 1) := mul_nonneg hrnn hnn
        have hrew : (r : ℝ) * L * ygBound r (j - 1) 1 (r - 1) =
            L * ((r : ℝ) * ygBound r (j - 1) 1 (r - 1)) := by ring
        rw [hrew]
        nlinarith
      exact hstep1.trans (hstep2.trans hscale)

private lemma isGoodCover_1d_branch {r : ℕ} (hr : 1 ≤ r) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) {f : ℝ → ℝ}
    (hsq : ∀ x ∈ Set.Ioo a b, 0 ≤ f x ∧ f x ≤ 1)
    (hcd : ContDiffOn ℝ (r : ℕ) f (Set.Ioo a b))
    (h1 : ∀ x ∈ Set.Ioo a b, |iteratedDeriv 1 f x| ≤ 1)
    (hmono : ∀ k, 2 ≤ k → k ≤ r →
      MonotoneOn (iteratedDeriv k f) (Set.Ioo a b) ∨
        AntitoneOn (iteratedDeriv k f) (Set.Ioo a b)) :
    IsGoodCover r ((fun x => ![x, f x]) '' Set.Ioo a b) (4 * ygScale r + 1) := by
  let L : ℝ := (b - a) / 2
  have hL : 0 < L := by simp only [L]; linarith
  have hL1 : L ≤ 1 := by simp only [L]; linarith
  let m : ℝ := a + L
  have hm_mem : m ∈ Set.Ioo a b := ⟨by simp only [m, L]; linarith, by simp only [m, L]; linarith⟩
  have hsplit : (fun x => ![x, f x]) '' Set.Ioo a b =
      (((fun x => ![a + 1 * x, f (a + x)]) '' Set.Ioo 0 L) ∪
        ((fun x => ![b + (-1) * x, f (b - x)]) '' Set.Ioo 0 L)) ∪
        ({![m, f m]} : Set Point) := by
    ext z
    simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo]
    constructor
    · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
      rcases lt_trichotomy x m with hlt | rfl | hgt
      · left; left
        refine ⟨x - a, ⟨by linarith, by simp only [m] at hlt; linarith⟩, ?_⟩
        simp [add_sub_cancel]
      · right; rfl
      · left; right
        refine ⟨b - x, ⟨by linarith, by simp only [m, L] at hgt ⊢; linarith⟩, ?_⟩
        have hb1' : b + -1 * (b - x) = x := by ring
        have hb2' : b - (b - x) = x := by ring
        rw [hb1', hb2']
    · rintro ((⟨u, ⟨hu0, huL⟩, rfl⟩ | ⟨u, ⟨hu0, huL⟩, rfl⟩) | rfl)
      · exact ⟨a + u, ⟨by linarith, by simp only [L] at huL; linarith⟩, by simp⟩
      · refine ⟨b - u, ⟨by simp only [L] at huL; linarith, by linarith⟩, ?_⟩
        have : b + -1 * u = b - u := by ring
        rw [this]
      · exact ⟨m, hm_mem, rfl⟩
  rw [hsplit]
  have hmapL : ∀ u ∈ Set.Ioo 0 (2 * L), 1 * u + a ∈ Set.Ioo a b := fun u hu =>
    ⟨by linarith [hu.1], by simp only [L] at hu; linarith [hu.2]⟩
  have hmapR : ∀ u ∈ Set.Ioo 0 (2 * L), (-1 : ℝ) * u + b ∈ Set.Ioo a b := fun u hu =>
    ⟨by simp only [L] at hu; linarith [hu.2], by linarith [hu.1]⟩
  have hL_cd : ContDiffOn ℝ (r : ℕ) (fun u : ℝ => f (a + u)) (Set.Ioo 0 (2 * L)) := by
    have hfun : (fun u : ℝ => f (a + u)) = (fun u : ℝ => f (1 * u + a)) := by ext u; ring_nf
    rw [hfun]
    exact hcd.comp ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const) hmapL
  have hR_cd : ContDiffOn ℝ (r : ℕ) (fun u : ℝ => f (b - u)) (Set.Ioo 0 (2 * L)) := by
    have hfun : (fun u : ℝ => f (b - u)) = (fun u : ℝ => f ((-1 : ℝ) * u + b)) := by ext u; ring_nf
    rw [hfun]
    exact hcd.comp ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const) hmapR
  have hL_deriv : ∀ k ≤ r, ∀ u ∈ Set.Ioo 0 (2 * L),
      iteratedDeriv k (fun t : ℝ => f (a + t)) u = iteratedDeriv k f (a + u) := by
    intro k hk u hu
    have hfun : (fun t : ℝ => f (a + t)) = (fun t : ℝ => f (1 * t + a)) := by ext t; ring_nf
    rw [hfun, iteratedDeriv_comp_affine_on isOpen_Ioo isOpen_Ioo hmapL k
      (hcd.of_le (by exact_mod_cast hk)) u hu]
    simp [add_comm]
  have hR_deriv : ∀ k ≤ r, ∀ u ∈ Set.Ioo 0 (2 * L),
      iteratedDeriv k (fun t : ℝ => f (b - t)) u = (-1 : ℝ) ^ k * iteratedDeriv k f (b - u) := by
    intro k hk u hu
    have hfun : (fun t : ℝ => f (b - t)) = (fun t : ℝ => f ((-1 : ℝ) * t + b)) := by ext t; ring_nf
    rw [hfun, iteratedDeriv_comp_affine_on isOpen_Ioo isOpen_Ioo hmapR k
      (hcd.of_le (by exact_mod_cast hk)) u hu]
    have : -1 * u + b = b - u := by ring
    rw [this]
  have hcovL : IsGoodCover r ((fun x => ![a + 1 * x, f (a + x)]) '' Set.Ioo 0 L) (2 * ygScale r) := by
    apply isGoodCover_half_branch hr hL hL1 (Or.inl rfl)
    · intro x hx; exact ⟨by linarith [hx.1], by simp only [L] at hx; linarith [hx.2]⟩
    · intro x hx; exact hsq (a + x) ⟨by linarith [hx.1], by simp only [L] at hx; linarith [hx.2]⟩
    · exact hL_cd
    · intro x hx
      rw [hL_deriv 1 hr x hx]
      exact h1 (a + x) ⟨by linarith [hx.1], by simp only [L] at hx; linarith [hx.2]⟩
    · intro k hk2 hkr
      rcases hmono k hk2 hkr with hinc | hdec
      · left
        intro u hu v hv huv
        rw [hL_deriv k hkr u hu, hL_deriv k hkr v hv]
        exact hinc ⟨by linarith [hu.1], by simp only [L] at hu; linarith [hu.2]⟩
          ⟨by linarith [hv.1], by simp only [L] at hv; linarith [hv.2]⟩ (by linarith)
      · right
        intro u hu v hv huv
        rw [hL_deriv k hkr u hu, hL_deriv k hkr v hv]
        exact hdec ⟨by linarith [hu.1], by simp only [L] at hu; linarith [hu.2]⟩
          ⟨by linarith [hv.1], by simp only [L] at hv; linarith [hv.2]⟩ (by linarith)
  have hcovR : IsGoodCover r ((fun x => ![b + (-1) * x, f (b - x)]) '' Set.Ioo 0 L) (2 * ygScale r) := by
    apply isGoodCover_half_branch hr hL hL1 (Or.inr rfl)
    · intro x hx; exact ⟨by simp only [L] at hx; linarith [hx.2], by linarith [hx.1]⟩
    · intro x hx; exact hsq (b - x) ⟨by simp only [L] at hx; linarith [hx.2], by linarith [hx.1]⟩
    · exact hR_cd
    · intro x hx
      rw [hR_deriv 1 hr x hx, pow_one, neg_one_mul, abs_neg]
      exact h1 (b - x) ⟨by simp only [L] at hx; linarith [hx.2], by linarith [hx.1]⟩
    · intro k hk2 hkr
      rcases neg_one_pow_eq_or ℝ k with hpow | hpow
      · rcases hmono k hk2 hkr with hinc | hdec
        · right
          intro u hu v hv huv
          rw [hR_deriv k hkr u hu, hR_deriv k hkr v hv, hpow, one_mul, one_mul]
          exact hinc ⟨by simp only [L] at hv; linarith [hv.2], by linarith [hv.1]⟩
            ⟨by simp only [L] at hu; linarith [hu.2], by linarith [hu.1]⟩ (by linarith)
        · left
          intro u hu v hv huv
          rw [hR_deriv k hkr u hu, hR_deriv k hkr v hv, hpow, one_mul, one_mul]
          exact hdec ⟨by simp only [L] at hv; linarith [hv.2], by linarith [hv.1]⟩
            ⟨by simp only [L] at hu; linarith [hu.2], by linarith [hu.1]⟩ (by linarith)
      · rcases hmono k hk2 hkr with hinc | hdec
        · left
          intro u hu v hv huv
          rw [hR_deriv k hkr u hu, hR_deriv k hkr v hv, hpow, neg_one_mul, neg_one_mul,
            neg_le_neg_iff]
          exact hinc ⟨by simp only [L] at hv; linarith [hv.2], by linarith [hv.1]⟩
            ⟨by simp only [L] at hu; linarith [hu.2], by linarith [hu.1]⟩ (by linarith)
        · right
          intro u hu v hv huv
          rw [hR_deriv k hkr u hu, hR_deriv k hkr v hv, hpow, neg_one_mul, neg_one_mul,
            neg_le_neg_iff]
          exact hdec ⟨by simp only [L] at hv; linarith [hv.2], by linarith [hv.1]⟩
            ⟨by simp only [L] at hu; linarith [hu.2], by linarith [hu.1]⟩ (by linarith)
  have hmid_sq : (![m, f m] : Point) ∈ square 0 1 := by
    intro c
    fin_cases c
    · change (0 : ℝ) ≤ m ∧ m ≤ 0 + 1
      exact ⟨by linarith [hm_mem.1], by linarith [hm_mem.2]⟩
    · change (0 : ℝ) ≤ f m ∧ f m ≤ 0 + 1
      have := hsq m hm_mem
      exact ⟨this.1, by linarith [this.2]⟩
  have htot := isGoodCover_union (isGoodCover_union hcovL hcovR) (isGoodCover_singleton hmid_sq)
  exact isGoodCover_mono htot (by omega)

/-! ### Section 5: Implicit branch smoothness, root-branch decomposition, and main theorem -/

private lemma hasFDerivAt_eval_prod (p : PlanePolynomial) (z₀ : ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => MvPolynomial.eval ![z.1, z.2] p)
      (MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 0 p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 1 p) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      z₀ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h := hasFDerivAt_const (𝕜 := ℝ) a z₀
    have hfun : (fun z : ℝ × ℝ => MvPolynomial.eval ![z.1, z.2] (MvPolynomial.C a)) = fun _ => a := by
      ext z; simp
    have hder : MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 0 (MvPolynomial.C a)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 1 (MvPolynomial.C a)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ = 0 := by
      apply ContinuousLinearMap.ext; intro v; simp
    rw [hfun, hder]
    exact h
  | add p₁ p₂ h₁ h₂ =>
    have hfun : (fun z : ℝ × ℝ => MvPolynomial.eval ![z.1, z.2] (p₁ + p₂)) =
        (fun z : ℝ × ℝ => MvPolynomial.eval ![z.1, z.2] p₁ + MvPolynomial.eval ![z.1, z.2] p₂) := by
      ext z; simp [map_add]
    have hder :
        MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 0 (p₁ + p₂)) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 1 (p₁ + p₂)) •
            ContinuousLinearMap.snd ℝ ℝ ℝ =
        (MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 0 p₁) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 1 p₁) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 0 p₂) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 1 p₂) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      apply ContinuousLinearMap.ext; intro v
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, map_add]; ring
    rw [hfun, hder]
    exact h₁.fun_add h₂
  | mul_X p₁ j h₁ =>
    fin_cases j
    · change HasFDerivAt (fun z : ℝ × ℝ => MvPolynomial.eval ![z.1, z.2] (p₁ * MvPolynomial.X 0))
        (MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 0 (p₁ * MvPolynomial.X 0)) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 1 (p₁ * MvPolynomial.X 0)) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) z₀
      have hfun : (fun z : ℝ × ℝ => MvPolynomial.eval ![z.1, z.2] (p₁ * MvPolynomial.X 0)) =
          (fun z : ℝ × ℝ => MvPolynomial.eval ![z.1, z.2] p₁ * z.1) := by
        ext z; simp [map_mul, MvPolynomial.eval_X]
      have hder :
          MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 0 (p₁ * MvPolynomial.X 0)) •
              ContinuousLinearMap.fst ℝ ℝ ℝ +
            MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 1 (p₁ * MvPolynomial.X 0)) •
              ContinuousLinearMap.snd ℝ ℝ ℝ =
          MvPolynomial.eval ![z₀.1, z₀.2] p₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
            z₀.1 • (MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 0 p₁) •
              ContinuousLinearMap.fst ℝ ℝ ℝ +
              MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 1 p₁) •
              ContinuousLinearMap.snd ℝ ℝ ℝ) := by
        apply ContinuousLinearMap.ext; intro v
        simp only [add_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
          Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
          MvPolynomial.eval_X, Matrix.cons_val_zero]
        norm_num
        ring
      rw [hfun, hder]
      exact h₁.fun_mul hasFDerivAt_fst
    · change HasFDerivAt (fun z : ℝ × ℝ => MvPolynomial.eval ![z.1, z.2] (p₁ * MvPolynomial.X 1))
        (MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 0 (p₁ * MvPolynomial.X 1)) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 1 (p₁ * MvPolynomial.X 1)) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) z₀
      have hfun : (fun z : ℝ × ℝ => MvPolynomial.eval ![z.1, z.2] (p₁ * MvPolynomial.X 1)) =
          (fun z : ℝ × ℝ => MvPolynomial.eval ![z.1, z.2] p₁ * z.2) := by
        ext z; simp [map_mul, MvPolynomial.eval_X]
      have hder :
          MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 0 (p₁ * MvPolynomial.X 1)) •
              ContinuousLinearMap.fst ℝ ℝ ℝ +
            MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 1 (p₁ * MvPolynomial.X 1)) •
              ContinuousLinearMap.snd ℝ ℝ ℝ =
          MvPolynomial.eval ![z₀.1, z₀.2] p₁ • ContinuousLinearMap.snd ℝ ℝ ℝ +
            z₀.2 • (MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 0 p₁) •
              ContinuousLinearMap.fst ℝ ℝ ℝ +
              MvPolynomial.eval ![z₀.1, z₀.2] (MvPolynomial.pderiv 1 p₁) •
              ContinuousLinearMap.snd ℝ ℝ ℝ) := by
        apply ContinuousLinearMap.ext; intro v
        simp only [add_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
          Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
          MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
        ring
      rw [hfun, hder]
      exact h₁.fun_mul hasFDerivAt_snd

private lemma hasDerivAt_implicit_of_continuousAt {p : PlanePolynomial} {f : ℝ → ℝ} {x₀ : ℝ}
    (hcont : ContinuousAt f x₀)
    (heval : ∀ᶠ x in nhds x₀, MvPolynomial.eval ![x, f x] p = 0)
    (hpy : MvPolynomial.eval ![x₀, f x₀] (MvPolynomial.pderiv 1 p) ≠ 0) :
    HasDerivAt f
      (-MvPolynomial.eval ![x₀, f x₀] (MvPolynomial.pderiv 0 p) /
        MvPolynomial.eval ![x₀, f x₀] (MvPolynomial.pderiv 1 p)) x₀ := by
  set y₀ := f x₀
  set A := MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 0 p)
  set B := MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 p)
  have hBpos : 0 < |B| := abs_pos.mpr hpy
  have hev0 : MvPolynomial.eval ![x₀, y₀] p = 0 := heval.self_of_nhds
  have htend : Filter.Tendsto (fun x : ℝ => (x, f x)) (nhds x₀) (nhds (x₀, y₀)) :=
    continuousAt_id.prodMk hcont
  have hlittle := (hasFDerivAt_eval_prod p (x₀, y₀)).isLittleO
  have hlin_err : ∀ ε > 0, ∀ᶠ x in nhds x₀,
      |A * (x - x₀) + B * (f x - y₀)| ≤ ε * (|x - x₀| + |f x - y₀|) := by
    intro ε hε
    have h1 := htend.eventually (Asymptotics.isLittleO_iff.mp hlittle hε)
    filter_upwards [h1, heval] with x hx hpx
    have hnorm_prod : ‖(x, f x) - (x₀, y₀)‖ ≤ |x - x₀| + |f x - y₀| := by
      rw [Prod.norm_def]
      exact max_le (by simp [Real.norm_eq_abs, abs_nonneg]) (by simp [Real.norm_eq_abs, abs_nonneg])
    have hlhs : ‖MvPolynomial.eval ![x, f x] p - MvPolynomial.eval ![x₀, y₀] p -
        (A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ)
          ((x, f x) - (x₀, y₀))‖ = |A * (x - x₀) + B * (f x - y₀)| := by
      simp only [hpx, hev0, sub_self, zero_sub, norm_neg, Real.norm_eq_abs,
        add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub,
        smul_eq_mul]
    rw [hlhs] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left hnorm_prod hε.le)
  set K : ℝ := (|A| + |B| / 2) / (|B| / 2)
  have hKnn : 0 ≤ K := by positivity
  have hlip : ∀ᶠ x in nhds x₀, |f x - y₀| ≤ K * |x - x₀| := by
    filter_upwards [hlin_err (|B| / 2) (half_pos hBpos)] with x hx
    have htri : |B| * |f x - y₀| - |A| * |x - x₀| ≤ |A * (x - x₀) + B * (f x - y₀)| := by
      have h1 : |B * (f x - y₀)| ≤ |A * (x - x₀) + B * (f x - y₀)| + |A * (x - x₀)| := by
        have := abs_sub (A * (x - x₀) + B * (f x - y₀)) (A * (x - x₀))
        have hsub : A * (x - x₀) + B * (f x - y₀) - A * (x - x₀) = B * (f x - y₀) := by ring
        rw [hsub] at this
        linarith
      rw [abs_mul, abs_mul] at h1
      linarith
    have hstep : (|B| / 2) * |f x - y₀| ≤ (|A| + |B| / 2) * |x - x₀| := by linarith
    have hB2pos : 0 < |B| / 2 := half_pos hBpos
    calc
      |f x - y₀| = ((|B| / 2) * |f x - y₀|) / (|B| / 2) := by field_simp [hB2pos.ne']
      _ ≤ ((|A| + |B| / 2) * |x - x₀|) / (|B| / 2) :=
        div_le_div_of_nonneg_right hstep hB2pos.le
      _ = K * |x - x₀| := by simp only [K]; ring
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set ε : ℝ := c * |B| / (1 + K)
  have hεpos : 0 < ε := div_pos (mul_pos hc hBpos) (by linarith)
  filter_upwards [hlip, hlin_err ε hεpos] with x hxlip hxerr
  simp only [Real.norm_eq_abs, smul_eq_mul]
  have halg : |B| * |f x - y₀ - (x - x₀) * (-A / B)| = |A * (x - x₀) + B * (f x - y₀)| := by
    rw [← abs_mul]
    congr 1
    field_simp [hpy]
    ring
  have hmul_le : |B| * |f x - y₀ - (x - x₀) * (-A / B)| ≤ |B| * (c * |x - x₀|) := by
    rw [halg]
    have h1 : |x - x₀| + |f x - y₀| ≤ (1 + K) * |x - x₀| := by linarith
    calc
      |A * (x - x₀) + B * (f x - y₀)| ≤ ε * (|x - x₀| + |f x - y₀|) := hxerr
      _ ≤ ε * ((1 + K) * |x - x₀|) := mul_le_mul_of_nonneg_left h1 hεpos.le
      _ = |B| * (c * |x - x₀|) := by
        simp only [ε]
        have h1K : (1 + K) ≠ 0 := by linarith
        field_simp [h1K]
  exact le_of_mul_le_mul_left hmul_le hBpos

private lemma hasDerivAt_of_implicit_branch {p : PlanePolynomial} {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioo a b))
    (heval : ∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, f x] p = 0)
    (hpy : ∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p) ≠ 0) :
    ∀ x ∈ Set.Ioo a b,
      HasDerivAt f
        (-MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 p) /
          MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p)) x := by
  intro x hx
  apply hasDerivAt_implicit_of_continuousAt
  · exact hcont.continuousAt (isOpen_Ioo.mem_nhds hx)
  · exact Filter.eventually_iff_exists_mem.mpr ⟨Set.Ioo a b, isOpen_Ioo.mem_nhds hx, heval⟩
  · exact hpy x hx

private lemma contDiffOn_of_implicit_branch {p : PlanePolynomial} {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioo a b))
    (heval : ∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, f x] p = 0)
    (hpy : ∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p) ≠ 0) :
    ∀ n : ℕ, ContDiffOn ℝ (n : ℕ) f (Set.Ioo a b) := by
  have hder := hasDerivAt_of_implicit_branch hcont heval hpy
  intro n
  induction n with
  | zero =>
    exact contDiffOn_zero.mpr hcont
  | succ n ih =>
    have hsucc : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) f (Set.Ioo a b) := by
      rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun x hx => (hder x hx).differentiableAt.differentiableWithinAt, ?_, ?_⟩
      · intro h; simp at h
      · have hcd_pair : ContDiffOn ℝ (n : ℕ) (fun x : ℝ => (![x, f x] : Point)) (Set.Ioo a b) := by
          rw [contDiffOn_pi]
          intro c
          fin_cases c
          · exact contDiffOn_id
          · exact ih
        have hnum : ContDiffOn ℝ (n : ℕ)
            (fun x : ℝ => -MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 p)) (Set.Ioo a b) :=
          (((contDiff_eval_planePoly (MvPolynomial.pderiv 0 p)).contDiffOn.of_le
            (by exact_mod_cast le_top)).comp hcd_pair (fun _ _ => Set.mem_univ _)).neg
        have hden : ContDiffOn ℝ (n : ℕ)
            (fun x : ℝ => MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p)) (Set.Ioo a b) :=
          ((contDiff_eval_planePoly (MvPolynomial.pderiv 1 p)).contDiffOn.of_le
            (by exact_mod_cast le_top)).comp hcd_pair (fun _ _ => Set.mem_univ _)
        have hquot : ContDiffOn ℝ (n : ℕ)
            (fun x : ℝ => -MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 p) /
              MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p)) (Set.Ioo a b) :=
          hnum.div hden hpy
        exact hquot.congr (fun x hx => (hder x hx).deriv)
    simpa [Nat.cast_add, Nat.cast_one] using hsucc

private lemma sign_dichotomy_Ioo {a b : ℝ} {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Ioo a b))
    (hnz : ∀ x ∈ Set.Ioo a b, g x ≠ 0) :
    (∀ x ∈ Set.Ioo a b, 0 < g x) ∨ (∀ x ∈ Set.Ioo a b, g x < 0) := by
  by_contra h
  push Not at h
  rcases h with ⟨⟨x₁, hx₁, hg₁⟩, ⟨x₂, hx₂, hg₂⟩⟩
  rcases le_total x₁ x₂ with hle | hle
  · have hsub : Set.Icc x₁ x₂ ⊆ Set.Ioo a b := fun y hy =>
      ⟨lt_of_lt_of_le hx₁.1 hy.1, lt_of_le_of_lt hy.2 hx₂.2⟩
    have h0mem : (0 : ℝ) ∈ Set.Icc (g x₁) (g x₂) := ⟨hg₁, hg₂⟩
    obtain ⟨c, hc_mem, hgc⟩ := intermediate_value_Icc hle (hcont.mono hsub) h0mem
    exact hnz c (hsub hc_mem) hgc
  · have hsub : Set.Icc x₂ x₁ ⊆ Set.Ioo a b := fun y hy =>
      ⟨lt_of_lt_of_le hx₂.1 hy.1, lt_of_le_of_lt hy.2 hx₁.2⟩
    have h0mem : (0 : ℝ) ∈ Set.Icc (g x₁) (g x₂) := ⟨hg₁, hg₂⟩
    obtain ⟨c, hc_mem, hgc⟩ := intermediate_value_Icc' hle (hcont.mono hsub) h0mem
    exact hnz c (hsub hc_mem) hgc

private lemma branch_derivatives_monotone {p : PlanePolynomial} {r : ℕ} {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioo a b))
    (heval : ∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, f x] p = 0)
    (hpy : ∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p) ≠ 0)
    (hQ : ∀ k, 2 ≤ k → k ≤ r + 1 →
      p ∣ derivPoly p k ∨ ∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, f x] (derivPoly p k) ≠ 0) :
    ∀ k, 2 ≤ k → k ≤ r →
      MonotoneOn (iteratedDeriv k f) (Set.Ioo a b) ∨
        AntitoneOn (iteratedDeriv k f) (Set.Ioo a b) := by
  have hcd := contDiffOn_of_implicit_branch hcont heval hpy (r + 1)
  have hder := hasDerivAt_of_implicit_branch hcont heval hpy
  intro k hk2 hkr
  have hcont_k : ContinuousOn (iteratedDeriv k f) (Set.Ioo a b) :=
    continuousOn_iteratedDeriv_of_contDiffOn isOpen_Ioo hcd (by omega)
  have hdiff_k : DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo a b) :=
    fun x hx => (hasDerivAt_iteratedDeriv_of_contDiffOn isOpen_Ioo hcd hx (by omega)).differentiableAt.differentiableWithinAt
  have hformula : ∀ x ∈ Set.Ioo a b,
      deriv (iteratedDeriv k f) x =
        MvPolynomial.eval ![x, f x] (derivPoly p (k + 1)) /
          (MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p)) ^ (2 * (k + 1) - 1) := by
    intro x hx
    rw [← iteratedDeriv_succ]
    exact iteratedDeriv_eq_derivPoly hcd hder hpy (k + 1) (by omega) (by omega) x hx
  rcases hQ (k + 1) (by omega) (by omega) with hdvd | hnz
  · left
    apply monotoneOn_of_deriv_nonneg (convex_Ioo a b) hcont_k (hdiff_k.mono interior_subset)
    intro x hx
    have hx' : x ∈ Set.Ioo a b := interior_subset hx
    rw [hformula x hx']
    rcases hdvd with ⟨q, hq⟩
    have h0 : MvPolynomial.eval ![x, f x] (derivPoly p (k + 1)) = 0 := by
      rw [hq, map_mul, heval x hx', zero_mul]
    rw [h0, zero_div]
  · have hcont_succ : ContinuousOn (iteratedDeriv (k + 1) f) (Set.Ioo a b) :=
      continuousOn_iteratedDeriv_of_contDiffOn isOpen_Ioo hcd (by omega)
    have hnz_succ : ∀ x ∈ Set.Ioo a b, iteratedDeriv (k + 1) f x ≠ 0 := by
      intro x hx
      rw [iteratedDeriv_succ, hformula x hx]
      exact div_ne_zero (hnz x hx) (pow_ne_zero _ (hpy x hx))
    rcases sign_dichotomy_Ioo hcont_succ hnz_succ with hpos | hneg
    · left
      apply monotoneOn_of_deriv_nonneg (convex_Ioo a b) hcont_k (hdiff_k.mono interior_subset)
      intro x hx
      have hx' : x ∈ Set.Ioo a b := interior_subset hx
      rw [← iteratedDeriv_succ]
      exact (hpos x hx').le
    · right
      apply antitoneOn_of_deriv_nonpos (convex_Ioo a b) hcont_k (hdiff_k.mono interior_subset)
      intro x hx
      have hx' : x ∈ Set.Ioo a b := interior_subset hx
      rw [← iteratedDeriv_succ]
      exact (hneg x hx').le

private lemma image_strictMono_Ioo {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioo a b))
    (hmono : StrictMonoOn f (Set.Ioo a b) ∨ StrictAntiOn f (Set.Ioo a b))
    (hbd : ∀ x ∈ Set.Ioo a b, f x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c d : ℝ, 0 ≤ c ∧ c < d ∧ d ≤ 1 ∧ f '' Set.Ioo a b = Set.Ioo c d := by
  let S : Set ℝ := f '' Set.Ioo a b
  have hne : S.Nonempty := ⟨f ((a + b) / 2), (a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hbddL : BddBelow S := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (hbd x hx).1.le⟩
  have hbddU : BddAbove S := ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact (hbd x hx).2.le⟩
  let c : ℝ := sInf S
  let d : ℝ := sSup S
  have hc0 : 0 ≤ c := le_csInf hne (by rintro _ ⟨x, hx, rfl⟩; exact (hbd x hx).1.le)
  have hd1 : d ≤ 1 := csSup_le hne (by rintro _ ⟨x, hx, rfl⟩; exact (hbd x hx).2.le)
  have hx1_mem : (2 * a + b) / 3 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hx2_mem : (a + 2 * b) / 3 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hlt12 : (2 * a + b) / 3 < (a + 2 * b) / 3 := by linarith
  have hcd : c < d := by
    have hm1 : f ((2 * a + b) / 3) ∈ S := ⟨_, hx1_mem, rfl⟩
    have hm2 : f ((a + 2 * b) / 3) ∈ S := ⟨_, hx2_mem, rfl⟩
    rcases hmono with hinc | hdec
    · exact lt_of_le_of_lt (csInf_le hbddL hm1) (lt_of_lt_of_le (hinc hx1_mem hx2_mem hlt12) (le_csSup hbddU hm2))
    · exact lt_of_le_of_lt (csInf_le hbddL hm2) (lt_of_lt_of_le (hdec hx1_mem hx2_mem hlt12) (le_csSup hbddU hm1))
  refine ⟨c, d, hc0, hcd, hd1, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hL_mem : (a + x) / 2 ∈ Set.Ioo a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hR_mem : (x + b) / 2 ∈ Set.Ioo a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hmL : f ((a + x) / 2) ∈ S := ⟨_, hL_mem, rfl⟩
    have hmR : f ((x + b) / 2) ∈ S := ⟨_, hR_mem, rfl⟩
    rcases hmono with hinc | hdec
    · exact ⟨lt_of_le_of_lt (csInf_le hbddL hmL) (hinc hL_mem hx (by linarith [hx.1])),
        lt_of_lt_of_le (hinc hx hR_mem (by linarith [hx.2])) (le_csSup hbddU hmR)⟩
    · exact ⟨lt_of_le_of_lt (csInf_le hbddL hmR) (hdec hx hR_mem (by linarith [hx.2])),
        lt_of_lt_of_le (hdec hL_mem hx (by linarith [hx.1])) (le_csSup hbddU hmL)⟩
  · intro hy
    obtain ⟨y₁, hy₁S, hy₁lt⟩ := exists_lt_of_csInf_lt hne hy.1
    obtain ⟨y₂, hy₂S, hy₂gt⟩ := exists_lt_of_lt_csSup hne hy.2
    have hconn : IsPreconnected S := isPreconnected_Ioo.image f hcont
    exact hconn.ordConnected.out hy₁S hy₂S ⟨hy₁lt.le, hy₂gt.le⟩

private lemma continuousOn_invFunOn_strictMono {a b c d : ℝ} {f : ℝ → ℝ}
    (hmono : StrictMonoOn f (Set.Ioo a b) ∨ StrictAntiOn f (Set.Ioo a b))
    (himg : f '' Set.Ioo a b = Set.Ioo c d) :
    ContinuousOn (Function.invFunOn f (Set.Ioo a b)) (Set.Ioo c d) := by
  let g := Function.invFunOn f (Set.Ioo a b)
  intro y₀ hy₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hy₀_img : y₀ ∈ f '' Set.Ioo a b := himg.symm ▸ hy₀
  have hx₀_mem : g y₀ ∈ Set.Ioo a b := Function.invFunOn_mem hy₀_img
  have hfg₀ : f (g y₀) = y₀ := Function.invFunOn_eq hy₀_img
  set x₀ := g y₀
  set η := min (ε / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2))
  have hηpos : 0 < η := lt_min (half_pos hε) (lt_min (half_pos (sub_pos.mpr hx₀_mem.1))
    (half_pos (sub_pos.mpr hx₀_mem.2)))
  have hL_mem : x₀ - η ∈ Set.Ioo a b := by
    have h1 : η ≤ (x₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : η ≤ (b - x₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have hR_mem : x₀ + η ∈ Set.Ioo a b := by
    have h1 : η ≤ (x₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : η ≤ (b - x₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  rcases hmono with hinc | hdec
  · have hltL : f (x₀ - η) < y₀ := hfg₀ ▸ hinc hL_mem hx₀_mem (by linarith)
    have hltR : y₀ < f (x₀ + η) := hfg₀ ▸ hinc hx₀_mem hR_mem (by linarith)
    set δ := min (y₀ - f (x₀ - η)) (f (x₀ + η) - y₀)
    have hδpos : 0 < δ := lt_min (sub_pos.mpr hltL) (sub_pos.mpr hltR)
    refine ⟨δ, hδpos, fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hy_img : y ∈ f '' Set.Ioo a b := himg.symm ▸ hy
    have hgy_mem : g y ∈ Set.Ioo a b := Function.invFunOn_mem hy_img
    have hfgy : f (g y) = y := Function.invFunOn_eq hy_img
    have hδ1 : δ ≤ y₀ - f (x₀ - η) := min_le_left _ _
    have hδ2 : δ ≤ f (x₀ + η) - y₀ := min_le_right _ _
    have hy_lo : f (x₀ - η) < f (g y) := by rw [hfgy]; linarith [(abs_lt.mp hdist).1]
    have hy_hi : f (g y) < f (x₀ + η) := by rw [hfgy]; linarith [(abs_lt.mp hdist).2]
    have hgx_lo : x₀ - η < g y := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hy_lo; exact lt_irrefl _ hy_lo
      · exact lt_asymm hy_lo (hinc hgy_mem hL_mem hlt)
    have hgx_hi : g y < x₀ + η := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hy_hi; exact lt_irrefl _ hy_hi
      · exact lt_asymm hy_hi (hinc hR_mem hgy_mem hlt)
    have hηε : η ≤ ε / 2 := min_le_left _ _
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  · have hltR : f (x₀ + η) < y₀ := hfg₀ ▸ hdec hx₀_mem hR_mem (by linarith)
    have hltL : y₀ < f (x₀ - η) := hfg₀ ▸ hdec hL_mem hx₀_mem (by linarith)
    set δ := min (y₀ - f (x₀ + η)) (f (x₀ - η) - y₀)
    have hδpos : 0 < δ := lt_min (sub_pos.mpr hltR) (sub_pos.mpr hltL)
    refine ⟨δ, hδpos, fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hy_img : y ∈ f '' Set.Ioo a b := himg.symm ▸ hy
    have hgy_mem : g y ∈ Set.Ioo a b := Function.invFunOn_mem hy_img
    have hfgy : f (g y) = y := Function.invFunOn_eq hy_img
    have hδ1 : δ ≤ y₀ - f (x₀ + η) := min_le_left _ _
    have hδ2 : δ ≤ f (x₀ - η) - y₀ := min_le_right _ _
    have hy_lo : f (x₀ + η) < f (g y) := by rw [hfgy]; linarith [(abs_lt.mp hdist).1]
    have hy_hi : f (g y) < f (x₀ - η) := by rw [hfgy]; linarith [(abs_lt.mp hdist).2]
    have hgx_lo : x₀ - η < g y := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hy_hi; exact lt_irrefl _ hy_hi
      · exact lt_asymm hy_hi (hdec hgy_mem hL_mem hlt)
    have hgx_hi : g y < x₀ + η := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hy_lo; exact lt_irrefl _ hy_lo
      · exact lt_asymm hy_lo (hdec hR_mem hgy_mem hlt)
    have hηε : η ≤ ε / 2 := min_le_left _ _
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩

private lemma isGoodCover_smooth_branch_with_crit {p : PlanePolynomial} {r : ℕ} (hr : 1 ≤ r)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioo a b))
    (hbd : ∀ x ∈ Set.Ioo a b, f x ∈ Set.Ioo (0 : ℝ) 1)
    (heval : ∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, f x] p = 0)
    (hpy : ∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p) ≠ 0)
    (hplus : p ∣ (MvPolynomial.pderiv 0 p + MvPolynomial.pderiv 1 p) ∨
      ∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, f x]
        (MvPolynomial.pderiv 0 p + MvPolynomial.pderiv 1 p) ≠ 0)
    (hminus : p ∣ (MvPolynomial.pderiv 0 p - MvPolynomial.pderiv 1 p) ∨
      ∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, f x]
        (MvPolynomial.pderiv 0 p - MvPolynomial.pderiv 1 p) ≠ 0)
    (hQ : ∀ k, 2 ≤ k → k ≤ r + 1 →
      p ∣ derivPoly p k ∨ ∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, f x] (derivPoly p k) ≠ 0)
    (hQswap : ∀ k, 2 ≤ k → k ≤ r + 1 →
      p ∣ derivPolySwap p k ∨ ∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, f x] (derivPolySwap p k) ≠ 0) :
    IsGoodCover r ((fun x => ![x, f x]) '' Set.Ioo a b) (4 * ygScale r + 1) := by
  have hcd_r : ContDiffOn ℝ (r : ℕ) f (Set.Ioo a b) :=
    contDiffOn_of_implicit_branch hcont heval hpy r
  have hcd_2 : ContDiffOn ℝ (2 : ℕ) f (Set.Ioo a b) :=
    contDiffOn_of_implicit_branch hcont heval hpy 2
  have hder := hasDerivAt_of_implicit_branch hcont heval hpy
  have hmono_f := branch_derivatives_monotone hcont heval hpy hQ
  have hcover_flat : (∀ x ∈ Set.Ioo a b, |iteratedDeriv 1 f x| ≤ 1) →
      IsGoodCover r ((fun x => ![x, f x]) '' Set.Ioo a b) (4 * ygScale r + 1) := by
    intro h1
    exact isGoodCover_1d_branch hr ha0 hab hb1
      (fun x hx => ⟨(hbd x hx).1.le, (hbd x hx).2.le⟩) hcd_r h1 hmono_f
  rcases hplus with ⟨q, hq⟩ | hplus_nz
  · apply hcover_flat
    intro x hx
    rw [iteratedDeriv_one, (hder x hx).deriv]
    have h0 : MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 p) +
        MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p) = 0 := by
      have := congrArg (MvPolynomial.eval ![x, f x]) hq
      simp only [map_add, map_mul, heval x hx, zero_mul] at this
      exact this
    have heq : -MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 p) /
        MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p) = 1 := by
      have hpy0 := hpy x hx
      field_simp [hpy0]
      linarith
    rw [heq]; norm_num
  rcases hminus with ⟨q, hq⟩ | hminus_nz
  · apply hcover_flat
    intro x hx
    rw [iteratedDeriv_one, (hder x hx).deriv]
    have h0 : MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 p) -
        MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p) = 0 := by
      have := congrArg (MvPolynomial.eval ![x, f x]) hq
      simp only [map_sub, map_mul, heval x hx, zero_mul] at this
      exact this
    have heq : -MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 p) /
        MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p) = -1 := by
      have hpy0 := hpy x hx
      field_simp [hpy0]
      linarith
    rw [heq]; norm_num
  have hcont_abs : ContinuousOn (fun x => |iteratedDeriv 1 f x| - 1) (Set.Ioo a b) :=
    ((continuousOn_iteratedDeriv_of_contDiffOn isOpen_Ioo hcd_2 (by omega)).abs).sub continuousOn_const
  have hnz_abs : ∀ x ∈ Set.Ioo a b, |iteratedDeriv 1 f x| - 1 ≠ 0 := by
    intro x hx heq
    have habs1 : |iteratedDeriv 1 f x| = 1 := sub_eq_zero.mp heq
    rw [iteratedDeriv_one, (hder x hx).deriv] at habs1
    have hpy0 := hpy x hx
    rcases eq_or_eq_neg_of_abs_eq habs1 with h1 | h1
    · apply hplus_nz x hx
      simp only [map_add]
      have : -MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 p) =
          MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p) := by
        exact (div_eq_iff hpy0).mp h1 |> fun h => by linarith
      linarith
    · apply hminus_nz x hx
      simp only [map_sub]
      have : -MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 0 p) =
          -MvPolynomial.eval ![x, f x] (MvPolynomial.pderiv 1 p) := by
        exact (div_eq_iff hpy0).mp h1 |> fun h => by linarith
      linarith
  rcases sign_dichotomy_Ioo hcont_abs hnz_abs with hsteep | hflat
  · have hcont_d1 : ContinuousOn (iteratedDeriv 1 f) (Set.Ioo a b) :=
      continuousOn_iteratedDeriv_of_contDiffOn isOpen_Ioo hcd_2 (by omega)
    have hnz_d1 : ∀ x ∈ Set.Ioo a b, iteratedDeriv 1 f x ≠ 0 := by
      intro x hx h0
      have := hsteep x hx
      rw [h0, abs_zero] at this
      linarith
    have hstrict : StrictMonoOn f (Set.Ioo a b) ∨ StrictAntiOn f (Set.Ioo a b) := by
      rcases sign_dichotomy_Ioo hcont_d1 hnz_d1 with hpos | hneg
      · left
        apply strictMonoOn_of_deriv_pos (convex_Ioo a b) hcont
        intro x hx
        have hx' : x ∈ Set.Ioo a b := interior_subset hx
        rw [← iteratedDeriv_one]
        exact hpos x hx'
      · right
        apply strictAntiOn_of_deriv_neg (convex_Ioo a b) hcont
        intro x hx
        have hx' : x ∈ Set.Ioo a b := interior_subset hx
        rw [← iteratedDeriv_one]
        exact hneg x hx'
    obtain ⟨c, d, hc0, hcd_lt, hd1, himg⟩ := image_strictMono_Ioo hab hcont hstrict hbd
    let g := Function.invFunOn f (Set.Ioo a b)
    have hcont_g : ContinuousOn g (Set.Ioo c d) := continuousOn_invFunOn_strictMono hstrict himg
    have hy_img : ∀ y ∈ Set.Ioo c d, y ∈ f '' Set.Ioo a b := fun y hy => by rw [himg]; exact hy
    have hg_mem : ∀ y ∈ Set.Ioo c d, g y ∈ Set.Ioo a b := fun y hy =>
      Function.invFunOn_mem (hy_img y hy)
    have hfg : ∀ y ∈ Set.Ioo c d, f (g y) = y := fun y hy =>
      Function.invFunOn_eq (hy_img y hy)
    have hinj : Set.InjOn f (Set.Ioo a b) := by
      rcases hstrict with hinc | hdec
      · exact hinc.injOn
      · exact hdec.injOn
    have hgf : ∀ x ∈ Set.Ioo a b, g (f x) = x := by
      intro x hx
      have hfx : f x ∈ Set.Ioo c d := himg ▸ ⟨x, hx, rfl⟩
      exact hinj (hg_mem (f x) hfx) hx (hfg (f x) hfx)
    have hgraph_eq : (fun x => ![x, f x]) '' Set.Ioo a b =
        swapPt '' ((fun y => ![y, g y]) '' Set.Ioo c d) := by
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨![f x, g (f x)], ⟨f x, himg ▸ ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
        rw [hgf x hx]
        funext i; fin_cases i <;> rfl
      · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨g y, hg_mem y hy, ?_⟩
        rw [hfg y hy]
        funext i; fin_cases i <;> rfl
    have hswap_pt_eq : ∀ y : ℝ, swapPt ![y, g y] = ![g y, y] := fun y => by
      funext i; fin_cases i <;> rfl
    have heval_g : ∀ y ∈ Set.Ioo c d, MvPolynomial.eval ![y, g y] (swapPoly p) = 0 := by
      intro y hy
      rw [eval_swapPoly, hswap_pt_eq]
      have hpt : (![g y, y] : Point) = ![g y, f (g y)] := by rw [hfg y hy]
      rw [hpt]
      exact heval (g y) (hg_mem y hy)
    have hpy_g : ∀ y ∈ Set.Ioo c d,
        MvPolynomial.eval ![y, g y] (MvPolynomial.pderiv 1 (swapPoly p)) ≠ 0 := by
      intro y hy h0
      rw [pderiv_swapPoly] at h0
      have h1 : swapEquiv 1 = 0 := rfl
      rw [h1, eval_swapPoly, hswap_pt_eq] at h0
      have hpt : (![g y, y] : Point) = ![g y, f (g y)] := by rw [hfg y hy]
      rw [hpt] at h0
      have hd0 : iteratedDeriv 1 f (g y) = 0 := by
        rw [iteratedDeriv_one, (hder (g y) (hg_mem y hy)).deriv, h0]
        simp
      exact hnz_d1 (g y) (hg_mem y hy) hd0
    have hcd_g : ContDiffOn ℝ (r : ℕ) g (Set.Ioo c d) :=
      contDiffOn_of_implicit_branch hcont_g heval_g hpy_g r
    have hder_g := hasDerivAt_of_implicit_branch hcont_g heval_g hpy_g
    have h1_g : ∀ y ∈ Set.Ioo c d, |iteratedDeriv 1 g y| ≤ 1 := by
      intro y hy
      rw [iteratedDeriv_one, (hder_g y hy).deriv]
      have hnum_eq : MvPolynomial.eval ![y, g y] (MvPolynomial.pderiv 0 (swapPoly p)) =
          MvPolynomial.eval ![g y, f (g y)] (MvPolynomial.pderiv 1 p) := by
        rw [pderiv_swapPoly]
        have h0 : swapEquiv 0 = 1 := rfl
        rw [h0, eval_swapPoly, hswap_pt_eq, hfg y hy]
      have hden_eq : MvPolynomial.eval ![y, g y] (MvPolynomial.pderiv 1 (swapPoly p)) =
          MvPolynomial.eval ![g y, f (g y)] (MvPolynomial.pderiv 0 p) := by
        rw [pderiv_swapPoly]
        have h1 : swapEquiv 1 = 0 := rfl
        rw [h1, eval_swapPoly, hswap_pt_eq, hfg y hy]
      rw [hnum_eq, hden_eq]
      have hgt1 : 1 < |iteratedDeriv 1 f (g y)| := by linarith [hsteep (g y) (hg_mem y hy)]
      rw [iteratedDeriv_one, (hder (g y) (hg_mem y hy)).deriv, abs_div, abs_neg] at hgt1
      rw [abs_div, abs_neg]
      have hpx_pos : 0 < |MvPolynomial.eval ![g y, f (g y)] (MvPolynomial.pderiv 0 p)| := by
        have hpy_pos : 0 < |MvPolynomial.eval ![g y, f (g y)] (MvPolynomial.pderiv 1 p)| :=
          abs_pos.mpr (hpy (g y) (hg_mem y hy))
        rw [one_lt_div hpy_pos] at hgt1
        exact hpy_pos.trans hgt1
      have hpy_pos : 0 < |MvPolynomial.eval ![g y, f (g y)] (MvPolynomial.pderiv 1 p)| :=
        abs_pos.mpr (hpy (g y) (hg_mem y hy))
      rw [one_lt_div hpy_pos] at hgt1
      rw [div_le_one hpx_pos]
      exact hgt1.le
    have hQ_g : ∀ k, 2 ≤ k → k ≤ r + 1 →
        swapPoly p ∣ derivPoly (swapPoly p) k ∨
          ∀ y ∈ Set.Ioo c d, MvPolynomial.eval ![y, g y] (derivPoly (swapPoly p) k) ≠ 0 := by
      intro k hk2 hkr1
      rcases hQswap k hk2 hkr1 with hdvd | hnz
      · left
        have h1 := map_dvd swapPoly hdvd
        simpa [derivPolySwap, swapPoly_involutive] using h1
      · right
        intro y hy
        have heq : MvPolynomial.eval ![y, g y] (derivPoly (swapPoly p) k) =
            MvPolynomial.eval ![g y, f (g y)] (derivPolySwap p k) := by
          rw [derivPolySwap, eval_swapPoly, hfg y hy]
          have hpt : (![y, g y] : Point) = swapPt ![g y, y] := by
            funext i; fin_cases i <;> rfl
          rw [hpt]
        rw [heq]
        exact hnz (g y) (hg_mem y hy)
    have hmono_g := branch_derivatives_monotone hcont_g heval_g hpy_g hQ_g
    rw [hgraph_eq]
    apply isGoodCover_swapPt
    exact isGoodCover_1d_branch hr hc0 hcd_lt hd1
      (fun y hy => ⟨by linarith [(hg_mem y hy).1], by linarith [(hg_mem y hy).2]⟩)
      hcd_g h1_g hmono_g
  · apply hcover_flat
    intro x hx
    linarith [hflat x hx]

private lemma hasDerivAt_eval_y (p : PlanePolynomial) (x y' : ℝ) :
    HasDerivAt (fun t : ℝ => MvPolynomial.eval ![x, t] p)
      (MvPolynomial.eval ![x, y'] (MvPolynomial.pderiv 1 p)) y' := by
  have h := hasDerivAt_eval_curve (q := swapPoly p) (f := fun _ => x) (x := y') (f' := 0)
    (hasDerivAt_const y' x)
  have hfun : (fun t : ℝ => MvPolynomial.eval ![t, x] (swapPoly p)) =
      (fun t : ℝ => MvPolynomial.eval ![x, t] p) := by
    ext t
    rw [eval_swapPoly]
    have hpt : swapPt ![t, x] = ![x, t] := by funext i; fin_cases i <;> rfl
    rw [hpt]
  have hval : MvPolynomial.eval ![y', x] (MvPolynomial.pderiv 0 (swapPoly p)) +
      MvPolynomial.eval ![y', x] (MvPolynomial.pderiv 1 (swapPoly p)) * 0 =
      MvPolynomial.eval ![x, y'] (MvPolynomial.pderiv 1 p) := by
    rw [mul_zero, add_zero, pderiv_swapPoly]
    have h0' : swapEquiv 0 = 1 := rfl
    rw [h0', eval_swapPoly]
    have hpt : swapPt ![y', x] = ![x, y'] := by funext i; fin_cases i <;> rfl
    rw [hpt]
  rw [hfun, hval] at h
  exact h

private lemma continuous_eval_prod (q : PlanePolynomial) :
    Continuous (fun z : ℝ × ℝ => MvPolynomial.eval ![z.1, z.2] q) := by
  have hpair : Continuous (fun z : ℝ × ℝ => (![z.1, z.2] : Point)) :=
    continuous_pi fun c => by
      fin_cases c
      · exact continuous_fst
      · exact continuous_snd
  exact (contDiff_eval_planePoly q).continuous.comp hpair

private lemma continuous_eval_y (p : PlanePolynomial) (x : ℝ) :
    Continuous (fun t : ℝ => MvPolynomial.eval ![x, t] p) := by
  have hpair : Continuous (fun t : ℝ => (![x, t] : Point)) :=
    continuous_pi fun c => by
      fin_cases c
      · exact continuous_const
      · exact continuous_id
  exact (contDiff_eval_planePoly p).continuous.comp hpair

private lemma continuous_eval_x (p : PlanePolynomial) (y : ℝ) :
    Continuous (fun t : ℝ => MvPolynomial.eval ![t, y] p) := by
  have hpair : Continuous (fun t : ℝ => (![t, y] : Point)) :=
    continuous_pi fun c => by
      fin_cases c
      · exact continuous_id
      · exact continuous_const
  exact (contDiff_eval_planePoly p).continuous.comp hpair

private lemma exists_strictMono_box_pos (p : PlanePolynomial) (x₀ y₀ ε gap : ℝ)
    (hε : 0 < ε) (hgap_pos : 0 < gap) (hy0 : 0 < y₀) (hy1 : y₀ < 1)
    (hpos : 0 < MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 p)) :
    ∃ r₁ η : ℝ, 0 < r₁ ∧ 0 < η ∧ η < ε ∧ 0 < y₀ - η ∧ y₀ + η < 1 ∧ 2 * η < gap ∧
      ∀ x : ℝ, |x - x₀| < r₁ →
        StrictMonoOn (fun t : ℝ => MvPolynomial.eval ![x, t] p) (Set.Icc (y₀ - η) (y₀ + η)) := by
  have hcont_py := continuous_eval_prod (MvPolynomial.pderiv 1 p)
  obtain ⟨r₁, hr₁pos, hr₁_raw⟩ := Metric.continuousAt_iff.mp (hcont_py.continuousAt (x := (x₀, y₀)))
    (MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 p)) hpos
  have hr₁ : ∀ x y' : ℝ, |x - x₀| < r₁ → |y' - y₀| < r₁ →
      0 < MvPolynomial.eval ![x, y'] (MvPolynomial.pderiv 1 p) := by
    intro x y' hx hy'
    have hdist : dist (x, y') (x₀, y₀) < r₁ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hx hy'
    have hdiff := hr₁_raw hdist
    rw [Real.dist_eq, abs_lt] at hdiff
    linarith
  let η : ℝ := min (min (ε / 2) (r₁ / 2)) (min (min (y₀ / 2) ((1 - y₀) / 2)) (gap / 3))
  have hηpos : 0 < η := lt_min (lt_min (half_pos hε) (half_pos hr₁pos))
    (lt_min (lt_min (half_pos hy0) (half_pos (sub_pos.mpr hy1))) (by linarith))
  have hη_r1 : η < r₁ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hη_eps : η < ε := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hη_lo : 0 < y₀ - η := by
    have : η ≤ y₀ / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    linarith
  have hη_hi : y₀ + η < 1 := by
    have : η ≤ (1 - y₀) / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    linarith
  have hη_gap : 2 * η < gap := by
    have : η ≤ gap / 3 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  refine ⟨r₁, η, ?_⟩
  refine ⟨hr₁pos, hηpos, hη_eps, hη_lo, hη_hi, hη_gap, fun x hx => ?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc (y₀ - η) (y₀ + η)) (continuous_eval_y p x).continuousOn
  intro t ht
  have ht' : t ∈ Set.Icc (y₀ - η) (y₀ + η) := interior_subset ht
  rw [(hasDerivAt_eval_y p x t).deriv]
  exact hr₁ x t hx (abs_lt.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)

private lemma local_root_box_pos (p : PlanePolynomial) (x₀ y₀ ε gap : ℝ)
    (hε : 0 < ε) (hgap_pos : 0 < gap) (hy0 : 0 < y₀) (hy1 : y₀ < 1)
    (hev0 : MvPolynomial.eval ![x₀, y₀] p = 0)
    (hpos : 0 < MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 p)) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ η < ε ∧
      0 < y₀ - η ∧ y₀ + η < 1 ∧ 2 * η < gap ∧
      (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
        ∃! z ∈ Set.Icc (y₀ - η) (y₀ + η), MvPolynomial.eval ![x, z] p = 0) ∧
      (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
        MvPolynomial.eval ![x, y₀ - η] p ≠ 0 ∧ MvPolynomial.eval ![x, y₀ + η] p ≠ 0) := by
  obtain ⟨r₁, η, hr₁pos, hηpos, hη_eps, hη_lo, hη_hi, hη_gap, hmono_on⟩ :=
    exists_strictMono_box_pos p x₀ y₀ ε gap hε hgap_pos hy0 hy1 hpos
  have hmono0 := hmono_on x₀ (by simpa using hr₁pos)
  have hlo_neg : MvPolynomial.eval ![x₀, y₀ - η] p < 0 := by
    have := hmono0 ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : y₀ - η < y₀)
    linarith
  have hhi_pos : 0 < MvPolynomial.eval ![x₀, y₀ + η] p := by
    have := hmono0 ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : y₀ < y₀ + η)
    linarith
  obtain ⟨δL, hδLpos, hδL⟩ := Metric.continuousAt_iff.mp
    ((continuous_eval_x p (y₀ - η)).continuousAt (x := x₀))
    (-MvPolynomial.eval ![x₀, y₀ - η] p) (neg_pos.mpr hlo_neg)
  obtain ⟨δR, hδRpos, hδR⟩ := Metric.continuousAt_iff.mp
    ((continuous_eval_x p (y₀ + η)).continuousAt (x := x₀))
    (MvPolynomial.eval ![x₀, y₀ + η] p) hhi_pos
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ r₁ ∧ δ ≤ δL ∧ δ ≤ δR :=
    ⟨min r₁ (min δL δR), lt_min hr₁pos (lt_min hδLpos hδRpos),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨δ, hδpos, hδr1, hδLle, hδRle⟩ := hδ_ex
  have hsigns : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
      MvPolynomial.eval ![x, y₀ - η] p < 0 ∧ 0 < MvPolynomial.eval ![x, y₀ + η] p := by
    intro x hx
    have hxL : dist x x₀ < δL := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxR : dist x x₀ < δR := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hL := hδL hxL
    have hR := hδR hxR
    rw [Real.dist_eq, abs_lt] at hL hR
    exact ⟨by linarith, by linarith⟩
  refine ⟨η, δ, ?_⟩
  refine ⟨hηpos, hδpos, hη_eps, hη_lo, hη_hi, hη_gap, ?_, ?_⟩
  · intro x hx
    have hxr1 : |x - x₀| < r₁ := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hs := hsigns x hx
    obtain ⟨z, hz_mem, hzp⟩ := intermediate_value_Icc (by linarith : y₀ - η ≤ y₀ + η)
      (continuous_eval_y p x).continuousOn ⟨hs.1.le, hs.2.le⟩
    refine ⟨z, ⟨hz_mem, hzp⟩, fun w ⟨hw_mem, hwp⟩ => ?_⟩
    exact (hmono_on x hxr1).injOn hw_mem hz_mem (hwp.trans hzp.symm)
  · intro x hx
    have hs := hsigns x hx
    exact ⟨hs.1.ne, hs.2.ne'⟩

private lemma local_root_box_one (p : PlanePolynomial) (x₀ y₀ ε gap : ℝ)
    (hε : 0 < ε) (hgap_pos : 0 < gap) (hy0 : 0 < y₀) (hy1 : y₀ < 1)
    (hev0 : MvPolynomial.eval ![x₀, y₀] p = 0)
    (hyj_nz : MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 p) ≠ 0) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ η < ε ∧
      0 < y₀ - η ∧ y₀ + η < 1 ∧ 2 * η < gap ∧
      (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
        ∃! z ∈ Set.Icc (y₀ - η) (y₀ + η), MvPolynomial.eval ![x, z] p = 0) ∧
      (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
        MvPolynomial.eval ![x, y₀ - η] p ≠ 0 ∧ MvPolynomial.eval ![x, y₀ + η] p ≠ 0) := by
  rcases lt_or_gt_of_ne hyj_nz with hneg | hpos
  · have hpos' : 0 < MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 (-p)) := by
      simp [map_neg, hneg]
    have hev0' : MvPolynomial.eval ![x₀, y₀] (-p) = 0 := by simp [hev0]
    obtain ⟨η, δ, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      local_root_box_pos (-p) x₀ y₀ ε gap hε hgap_pos hy0 hy1 hev0' hpos'
    refine ⟨η, δ, ?_⟩
    refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_⟩
    · intro x hx
      obtain ⟨z, ⟨hz1, hz2⟩, hzu⟩ := h7 x hx
      refine ⟨z, ⟨hz1, by simpa [map_neg] using hz2⟩, fun w ⟨hw1, hw2⟩ =>
        hzu w ⟨hw1, by simp [hw2]⟩⟩
    · intro x hx
      have h := h8 x hx
      simpa [map_neg] using h
  · exact local_root_box_pos p x₀ y₀ ε gap hε hgap_pos hy0 hy1 hev0 hpos

private noncomputable def rootFinset (p : PlanePolynomial) (x : ℝ) : Finset ℝ := by
  classical
  exact (((asPolyY p).map (Polynomial.evalRingHom x)).roots.toFinset).filter (fun y => 0 < y ∧ y < 1)

private lemma mem_rootFinset_iff {p : PlanePolynomial}
    (hp : Irreducible p) (hpy_nz : MvPolynomial.pderiv 1 p ≠ 0) (x y : ℝ) :
    y ∈ rootFinset p x ↔ y ∈ Set.Ioo (0 : ℝ) 1 ∧ MvPolynomial.eval ![x, y] p = 0 := by
  classical
  have hsnz := sliceY_ne_zero hp hpy_nz x
  simp only [rootFinset, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hsnz,
    Polynomial.IsRoot.def, Set.mem_Ioo, and_comm]
  have hev : ((asPolyY p).map (Polynomial.evalRingHom x)).eval y = MvPolynomial.eval ![x, y] p :=
    eval_asPolyY p ![x, y]
  rw [hev]

private lemma local_root_separation {p : PlanePolynomial}
    (hp : Irreducible p) (hpy_nz : MvPolynomial.pderiv 1 p ≠ 0) {a b : ℝ}
    (h0 : ∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, 0] p ≠ 0)
    (h1 : ∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, 1] p ≠ 0)
    (hpy : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      MvPolynomial.eval ![x, y] p = 0 → MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 1 p) ≠ 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ Set.Ioo a b ∧
      ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
        ∃ hcard : (rootFinset p x).card = (rootFinset p x₀).card,
          ∀ j : Fin (rootFinset p x₀).card,
            |((rootFinset p x).orderEmbOfFin hcard) j -
              ((rootFinset p x₀).orderEmbOfFin rfl) j| < ε := by
  classical
  set s := (rootFinset p x₀).card
  let y : Fin s ↪o ℝ := (rootFinset p x₀).orderEmbOfFin rfl
  have hy_mem : ∀ j : Fin s, y j ∈ Set.Ioo (0 : ℝ) 1 ∧ MvPolynomial.eval ![x₀, y j] p = 0 :=
    fun j => (mem_rootFinset_iff hp hpy_nz x₀ (y j)).mp
      (Finset.orderEmbOfFin_mem (rootFinset p x₀) rfl j)
  have hcont_p := continuous_eval_prod p
  have hbox : ∀ j : Fin s, ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ η < ε ∧
      0 < y j - η ∧ y j + η < 1 ∧
      (∀ k : Fin s, j ≠ k → 2 * η < |y j - y k|) ∧
      (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
        ∃! z ∈ Set.Icc (y j - η) (y j + η), MvPolynomial.eval ![x, z] p = 0) ∧
      (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
        MvPolynomial.eval ![x, y j - η] p ≠ 0 ∧ MvPolynomial.eval ![x, y j + η] p ≠ 0) := by
    intro j
    have hyj_nz : MvPolynomial.eval ![x₀, y j] (MvPolynomial.pderiv 1 p) ≠ 0 :=
      hpy x₀ hx₀ (y j) (Set.Ioo_subset_Icc_self (hy_mem j).1) (hy_mem j).2
    let others : Finset (Fin s) := Finset.univ.filter (fun k => j ≠ k)
    have hsep_exists : ∃ gap > 0, ∀ k : Fin s, j ≠ k → gap ≤ |y j - y k| := by
      by_cases hne : others.Nonempty
      · refine ⟨others.inf' hne (fun k => |y j - y k|), ?_, fun k hk =>
          Finset.inf'_le (f := fun k => |y j - y k|)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)⟩
        show 0 < others.inf' hne (fun k => |y j - y k|)
        rw [Finset.lt_inf'_iff]
        intro k hk
        have hjk : j ≠ k := (Finset.mem_filter.mp hk).2
        exact abs_pos.mpr (sub_ne_zero.mpr (fun heq => hjk (y.injective heq)))
      · refine ⟨1, zero_lt_one, fun k hk => ?_⟩
        exfalso
        exact hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    obtain ⟨gap, hgap_pos, hgap_le⟩ := hsep_exists
    obtain ⟨η, δ, hηpos, hδpos, hη_eps, hη_lo, hη_hi, hη_gap, huniq, hend⟩ :=
      local_root_box_one p x₀ (y j) ε gap hε hgap_pos (hy_mem j).1.1 (hy_mem j).1.2 (hy_mem j).2 hyj_nz
    exact ⟨η, δ, hηpos, hδpos, hη_eps, hη_lo, hη_hi,
      fun k hk => hη_gap.trans_le (hgap_le k hk), huniq, hend⟩
  choose η δj hηpos hδjpos hη_eps hη_lo hη_hi hη_gap huniq hend using hbox
  let K : Set ℝ := Set.Icc (0 : ℝ) 1 \ (⋃ j : Fin s, Set.Ioo (y j - η j) (y j + η j))
  have hK_comp : IsCompact K := isCompact_Icc.diff (isOpen_iUnion fun _ => isOpen_Ioo)
  let N : Set (ℝ × ℝ) := {z | MvPolynomial.eval ![z.1, z.2] p ≠ 0}
  have hN_open : IsOpen N := isOpen_ne.preimage hcont_p
  have hsub_N : ({x₀} : Set ℝ) ×ˢ K ⊆ N := by
    rintro ⟨x, w⟩ ⟨hx_eq, hw_Icc, hw_not⟩
    rw [Set.mem_singleton_iff] at hx_eq
    change x = x₀ at hx_eq
    show MvPolynomial.eval ![x, w] p ≠ 0
    rw [hx_eq]
    intro hp0
    rcases eq_or_lt_of_le hw_Icc.1 with rfl | hw0
    · exact h0 x₀ hx₀ hp0
    rcases eq_or_lt_of_le hw_Icc.2 with rfl | hw1
    · exact h1 x₀ hx₀ hp0
    have hw_root : w ∈ rootFinset p x₀ := (mem_rootFinset_iff hp hpy_nz x₀ w).mpr ⟨⟨hw0, hw1⟩, hp0⟩
    have hw_range : w ∈ Set.range y := by
      have hrg := Finset.range_orderEmbOfFin (rootFinset p x₀) rfl
      simpa [y, hrg] using hw_root
    rcases hw_range with ⟨j, rfl⟩
    apply hw_not
    exact Set.mem_iUnion.mpr ⟨j, by linarith [hηpos j], by linarith [hηpos j]⟩
  obtain ⟨u, v, hu_open, _, hx₀u, hKv, huvN⟩ :=
    generalized_tube_lemma isCompact_singleton hK_comp hN_open hsub_N
  obtain ⟨δK, hδKpos, hδKsub⟩ := Metric.isOpen_iff.mp hu_open x₀ (hx₀u rfl)
  have hδ_all_exists : ∃ δ > 0, δ ≤ δK ∧ δ ≤ x₀ - a ∧ δ ≤ b - x₀ ∧ ∀ j : Fin s, δ ≤ δj j := by
    by_cases hs0 : (Finset.univ : Finset (Fin s)).Nonempty
    · let dmin := Finset.univ.inf' hs0 δj
      have hdmin_pos : 0 < dmin := (Finset.lt_inf'_iff hs0).mpr (fun j _ => hδjpos j)
      refine ⟨min (min δK dmin) (min (x₀ - a) (b - x₀)),
        lt_min (lt_min hδKpos hdmin_pos) (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2)),
        (min_le_left _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _),
        fun j => ((min_le_left _ _).trans (min_le_right _ _)).trans
          (Finset.inf'_le (f := δj) (Finset.mem_univ j))⟩
    · refine ⟨min δK (min (x₀ - a) (b - x₀)),
        lt_min hδKpos (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2)),
        min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _),
        fun j => (hs0 ⟨j, Finset.mem_univ j⟩).elim⟩
  obtain ⟨δ, hδpos, hδK, hδa, hδb, hδj⟩ := hδ_all_exists
  refine ⟨δ, hδpos, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun x hx => ?_⟩
  have hxj : ∀ j : Fin s, x ∈ Set.Ioo (x₀ - δj j) (x₀ + δj j) := fun j =>
    ⟨by linarith [hx.1, hδj j], by linarith [hx.2, hδj j]⟩
  let zfun : Fin s → ℝ := fun j => Classical.choose (huniq j x (hxj j))
  have hz_spec : ∀ j : Fin s,
      (zfun j ∈ Set.Icc (y j - η j) (y j + η j) ∧ MvPolynomial.eval ![x, zfun j] p = 0) ∧
      ∀ w, w ∈ Set.Icc (y j - η j) (y j + η j) ∧ MvPolynomial.eval ![x, w] p = 0 → w = zfun j :=
    fun j => Classical.choose_spec (huniq j x (hxj j))
  have hz_ioo : ∀ j : Fin s, zfun j ∈ Set.Ioo (y j - η j) (y j + η j) := by
    intro j
    have hm := (hz_spec j).1
    have he := hend j x (hxj j)
    refine ⟨lt_of_le_of_ne hm.1.1 (fun h => he.1 (h ▸ hm.2)),
      lt_of_le_of_ne hm.1.2 (fun h => he.2 (h ▸ hm.2))⟩
  have hz_strict : StrictMono zfun := by
    intro j₁ j₂ hlt
    have hy_lt : y j₁ < y j₂ := y.strictMono hlt
    have hgap1 := hη_gap j₁ j₂ hlt.ne
    have hgap2 := hη_gap j₂ j₁ hlt.ne'
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hy_lt)] at hgap1
    rw [abs_of_pos (sub_pos.mpr hy_lt)] at hgap2
    have h1 := (hz_ioo j₁).2
    have h2 := (hz_ioo j₂).1
    linarith
  have hxu : x ∈ u := hδKsub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hroots_eq : rootFinset p x = Finset.univ.image zfun := by
    ext w
    rw [mem_rootFinset_iff hp hpy_nz x w, Finset.mem_image]
    constructor
    · rintro ⟨hw01, hwp⟩
      have hw_notK : w ∉ K := by
        intro hwK
        have hmemN : (x, w) ∈ N := huvN (Set.mk_mem_prod hxu (hKv hwK))
        exact hmemN hwp
      have hw_inU : w ∈ ⋃ j : Fin s, Set.Ioo (y j - η j) (y j + η j) := by
        by_contra hnot
        exact hw_notK ⟨Set.Ioo_subset_Icc_self hw01, hnot⟩
      rcases Set.mem_iUnion.mp hw_inU with ⟨j, hj⟩
      exact ⟨j, Finset.mem_univ j, ((hz_spec j).2 w ⟨Set.Ioo_subset_Icc_self hj, hwp⟩).symm⟩
    · rintro ⟨j, _, rfl⟩
      exact ⟨⟨lt_trans (hη_lo j) (hz_ioo j).1, lt_trans (hz_ioo j).2 (hη_hi j)⟩, (hz_spec j).1.2⟩
  have hcard : (rootFinset p x).card = s := by
    rw [hroots_eq, Finset.card_image_of_injective _ hz_strict.injective, Finset.card_fin]
  refine ⟨hcard, fun j => ?_⟩
  have hemb_eq : zfun = (rootFinset p x).orderEmbOfFin hcard := by
    apply Finset.orderEmbOfFin_unique hcard
    · intro k
      rw [hroots_eq]
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
    · exact hz_strict
  rw [← hemb_eq]
  change |zfun j - y j| < ε
  have h1 := hz_ioo j
  have h2 := hη_eps j
  rw [abs_lt]
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

private lemma orderEmbOfFin_congr {s : Finset ℝ} {m n : ℕ} (h1 : s.card = m) (h2 : s.card = n)
    (hmn : m = n) (j : Fin m) :
    s.orderEmbOfFin h1 j = s.orderEmbOfFin h2 ⟨j.1, hmn ▸ j.2⟩ := by
  subst hmn
  rfl

private lemma exists_root_branches_on_Ioo {p : PlanePolynomial} {d : ℕ}
    (hp : Irreducible p) (hd : p.totalDegree ≤ d) (hpy_nz : MvPolynomial.pderiv 1 p ≠ 0)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (h0 : ∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, 0] p ≠ 0)
    (h1 : ∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, 1] p ≠ 0)
    (hpy : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      MvPolynomial.eval ![x, y] p = 0 → MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 1 p) ≠ 0) :
    ∃ (s : ℕ) (f : Fin s → ℝ → ℝ),
      s ≤ d ∧
      {z ∈ unitCurve p | z 0 ∈ Set.Ioo a b} =
        ⋃ j : Fin s, (fun x => ![x, f j x]) '' Set.Ioo a b ∧
      ∀ j : Fin s,
        ContinuousOn (f j) (Set.Ioo a b) ∧
        (∀ x ∈ Set.Ioo a b, f j x ∈ Set.Ioo (0 : ℝ) 1) ∧
        (∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, f j x] p = 0) := by
  classical
  have hmem_root := mem_rootFinset_iff hp hpy_nz
  let xmid : ℝ := (a + b) / 2
  have hxmid : xmid ∈ Set.Ioo a b := ⟨by simp only [xmid]; linarith, by simp only [xmid]; linarith⟩
  let s : ℕ := (rootFinset p xmid).card
  have hcard_const : ∀ x ∈ Set.Ioo a b, (rootFinset p x).card = s := by
    let U : Set ℝ := {x ∈ Set.Ioo a b | (rootFinset p x).card = s}
    let V : Set ℝ := {x ∈ Set.Ioo a b | (rootFinset p x).card ≠ s}
    have hU_open : IsOpen U := by
      rw [Metric.isOpen_iff]
      intro x hx
      obtain ⟨δ, hδpos, hδsub, hδeq⟩ :=
        local_root_separation hp hpy_nz h0 h1 hpy hx.1 zero_lt_one
      refine ⟨δ, hδpos, fun y hy => ?_⟩
      have hy' : y ∈ Set.Ioo (x - δ) (x + δ) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
        exact ⟨by linarith, by linarith⟩
      obtain ⟨hc, _⟩ := hδeq y hy'
      exact ⟨hδsub hy', hc.trans hx.2⟩
    have hV_open : IsOpen V := by
      rw [Metric.isOpen_iff]
      intro x hx
      obtain ⟨δ, hδpos, hδsub, hδeq⟩ :=
        local_root_separation hp hpy_nz h0 h1 hpy hx.1 zero_lt_one
      refine ⟨δ, hδpos, fun y hy => ?_⟩
      have hy' : y ∈ Set.Ioo (x - δ) (x + δ) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
        exact ⟨by linarith, by linarith⟩
      obtain ⟨hc, _⟩ := hδeq y hy'
      exact ⟨hδsub hy', fun heq => hx.2 (hc.symm.trans heq)⟩
    have hcov : Set.Ioo a b ⊆ U ∪ V := fun x hx => by
      by_cases h : (rootFinset p x).card = s
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    have hdisj : (Set.Ioo a b ∩ (U ∩ V)) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, ⟨_, h1'⟩, ⟨_, h2'⟩⟩
      exact h2' h1'
    have hneU : (Set.Ioo a b ∩ U).Nonempty := ⟨xmid, hxmid, hxmid, rfl⟩
    have hVempty : ¬ (Set.Ioo a b ∩ V).Nonempty := by
      intro hneV
      have h := isPreconnected_Ioo U V hU_open hV_open hcov hneU hneV
      rw [hdisj] at h
      exact Set.not_nonempty_empty h
    intro x hx
    by_contra hne
    exact hVempty ⟨x, hx, hx, hne⟩
  have hs_le : s ≤ d := by
    calc
      s ≤ (((asPolyY p).map (Polynomial.evalRingHom xmid)).roots.toFinset).card :=
        Finset.card_filter_le _ _
      _ ≤ ((asPolyY p).map (Polynomial.evalRingHom xmid)).roots.card := Multiset.toFinset_card_le _
      _ ≤ ((asPolyY p).map (Polynomial.evalRingHom xmid)).natDegree := Polynomial.card_roots' _
      _ ≤ (asPolyY p).natDegree := Polynomial.natDegree_map_le
      _ ≤ p.totalDegree := natDegree_asPolyY_le p
      _ ≤ d := hd
  let f : Fin s → ℝ → ℝ := fun j x =>
    if h : x ∈ Set.Ioo a b then ((rootFinset p x).orderEmbOfFin (hcard_const x h)) j else 0
  refine ⟨s, f, hs_le, ?_, fun j => ⟨?_, ?_, ?_⟩⟩
  · ext z
    simp only [Set.mem_ofPred_eq, unitCurve, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨⟨hz_sq, hz_ev⟩, hz0⟩
      have hz1_Icc : z 1 ∈ Set.Icc (0 : ℝ) 1 := by
        have := hz_sq 1
        simpa using this
      have hz1_ioo : z 1 ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne hz1_Icc.1 (fun h => h0 (z 0) hz0 ?_),
          lt_of_le_of_ne hz1_Icc.2 (fun h => h1 (z 0) hz0 ?_)⟩
        · have hpt : (![z 0, 0] : Point) = z := by funext i; fin_cases i <;> simp [h]
          rw [hpt]; exact hz_ev
        · have hpt : (![z 0, 1] : Point) = z := by funext i; fin_cases i <;> simp [h]
          rw [hpt]; exact hz_ev
      have hz1_mem : z 1 ∈ rootFinset p (z 0) := by
        rw [hmem_root]
        refine ⟨hz1_ioo, ?_⟩
        have hpt : (![z 0, z 1] : Point) = z := by funext i; fin_cases i <;> rfl
        rw [hpt]; exact hz_ev
      have hrg := Finset.range_orderEmbOfFin (rootFinset p (z 0)) (hcard_const (z 0) hz0)
      have hz1_rg : z 1 ∈ Set.range ((rootFinset p (z 0)).orderEmbOfFin (hcard_const (z 0) hz0)) := by
        rw [hrg]; exact hz1_mem
      rcases hz1_rg with ⟨j, hj⟩
      refine ⟨j, z 0, hz0, ?_⟩
      funext i
      fin_cases i
      · rfl
      · change f j (z 0) = z 1
        simp only [f, dif_pos hz0, hj]
    · rintro ⟨j, x, hx, rfl⟩
      have hmem : f j x ∈ rootFinset p x := by
        simp only [f, dif_pos hx]
        exact Finset.orderEmbOfFin_mem (rootFinset p x) (hcard_const x hx) j
      have hr := (hmem_root x (f j x)).mp hmem
      refine ⟨⟨fun i => ?_, hr.2⟩, hx⟩
      fin_cases i
      · change (0 : ℝ) ≤ x ∧ x ≤ 0 + 1
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · change (0 : ℝ) ≤ f j x ∧ f j x ≤ 0 + 1
        exact ⟨hr.1.1.le, by linarith [hr.1.2]⟩
  · intro x₀ hx₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδpos, hδsub, hδeq⟩ := local_root_separation hp hpy_nz h0 h1 hpy hx₀ hε
    refine ⟨δ, hδpos, fun x hx hdist => ?_⟩
    have hx' : x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) := by
      rw [Real.dist_eq, abs_lt] at hdist
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hc, hclose⟩ := hδeq x hx'
    rw [Real.dist_eq]
    simp only [f, dif_pos hx, dif_pos hx₀]
    have hidx := orderEmbOfFin_congr (hcard_const x hx) hc (hcard_const x₀ hx₀).symm j
    have hidx0 := orderEmbOfFin_congr (hcard_const x₀ hx₀) rfl (hcard_const x₀ hx₀).symm j
    rw [hidx, hidx0]
    exact hclose ⟨j.1, (hcard_const x₀ hx₀).symm ▸ j.2⟩
  · intro x hx
    have hmem : f j x ∈ rootFinset p x := by
      simp only [f, dif_pos hx]
      exact Finset.orderEmbOfFin_mem (rootFinset p x) (hcard_const x hx) j
    exact ((hmem_root x (f j x)).mp hmem).1
  · intro x hx
    have hmem : f j x ∈ rootFinset p x := by
      simp only [f, dif_pos hx]
      exact Finset.orderEmbOfFin_mem (rootFinset p x) (hcard_const x hx) j
    exact ((hmem_root x (f j x)).mp hmem).2

private lemma bezout_x_bound_list (d k : ℕ) (p : PlanePolynomial)
    (hp : Irreducible p) (hd : p.totalDegree ≤ d) (L : List PlanePolynomial)
    (hLdeg : ∀ q ∈ L, q.totalDegree ≤ k) :
    ∃ X : Finset ℝ, X.card ≤ L.length * ((d + k + 1) * max d k) ∧
      ∀ q ∈ L, ¬ p ∣ q → ∀ x : Point,
        MvPolynomial.eval x p = 0 → MvPolynomial.eval x q = 0 → x 0 ∈ X := by
  classical
  induction L with
  | nil =>
    exact ⟨∅, by simp, by simp⟩
  | cons q t ih =>
    obtain ⟨Xt, hXt_card, hXt⟩ := ih (fun q' hq' => hLdeg q' (List.mem_cons_of_mem q hq'))
    by_cases hdiv : p ∣ q
    · refine ⟨Xt, ?_, ?_⟩
      · calc
          Xt.card ≤ t.length * ((d + k + 1) * max d k) := hXt_card
          _ ≤ (t.length + 1) * ((d + k + 1) * max d k) :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
      · intro q' hq' hnd x hpx hqx
        rcases List.mem_cons.mp hq' with rfl | ht
        · exact (hnd hdiv).elim
        · exact hXt q' ht hnd x hpx hqx
    · obtain ⟨Xq, hXq_card, hXq⟩ := bezout_x_bound d k p q hp hdiv hd
        (hLdeg q List.mem_cons_self)
      refine ⟨Xq ∪ Xt, ?_, ?_⟩
      · calc
          (Xq ∪ Xt).card ≤ Xq.card + Xt.card := Finset.card_union_le _ _
          _ ≤ (d + k + 1) * max d k + t.length * ((d + k + 1) * max d k) :=
            Nat.add_le_add hXq_card hXt_card
          _ = (q :: t).length * ((d + k + 1) * max d k) := by
            rw [List.length_cons]
            ring
      · intro q' hq' hnd x hpx hqx
        rw [Finset.mem_union]
        rcases List.mem_cons.mp hq' with rfl | ht
        · exact Or.inl (hXq x hpx hqx)
        · exact Or.inr (hXt q' ht hnd x hpx hqx)

private lemma interval_partition_of_finset (X : Finset ℝ) (h0 : (0 : ℝ) ∈ X) (h1 : (1 : ℝ) ∈ X)
    (hsub : ∀ x ∈ X, 0 ≤ x ∧ x ≤ 1) :
    2 ≤ X.card ∧
    let pts : Fin X.card ↪o ℝ := X.orderEmbOfFin rfl
    (∀ i : Fin (X.card - 1),
      0 ≤ pts ⟨i.1, by omega⟩ ∧
      pts ⟨i.1, by omega⟩ < pts ⟨i.1 + 1, by omega⟩ ∧
      pts ⟨i.1 + 1, by omega⟩ ≤ 1 ∧
      ∀ x ∈ Set.Ioo (pts ⟨i.1, by omega⟩) (pts ⟨i.1 + 1, by omega⟩), x ∉ X) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, x ∈ X ∨
      ∃ i : Fin (X.card - 1), x ∈ Set.Ioo (pts ⟨i.1, by omega⟩) (pts ⟨i.1 + 1, by omega⟩)) := by
  classical
  have hcard2 : 2 ≤ X.card := by
    have hsub2 : ({(0 : ℝ), 1} : Finset ℝ) ⊆ X := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : ({(0 : ℝ), 1} : Finset ℝ).card = 2 := by
      rw [Finset.card_pair (by norm_num : (0 : ℝ) ≠ 1)]
    exact h2 ▸ Finset.card_le_card hsub2
  refine ⟨hcard2, ?_, ?_⟩
  · intro i
    let pts : Fin X.card ↪o ℝ := X.orderEmbOfFin rfl
    have hmem_l : pts ⟨i.1, by omega⟩ ∈ X := Finset.orderEmbOfFin_mem X rfl _
    have hmem_r : pts ⟨i.1 + 1, by omega⟩ ∈ X := Finset.orderEmbOfFin_mem X rfl _
    refine ⟨(hsub _ hmem_l).1, pts.strictMono (show (⟨i.1, by omega⟩ : Fin X.card) <
        ⟨i.1 + 1, by omega⟩ by simp [Fin.lt_def]), (hsub _ hmem_r).2, ?_⟩
    intro x hx hxX
    have hrg := Finset.range_orderEmbOfFin X rfl
    have hx_rg : x ∈ Set.range pts := by rw [hrg]; exact hxX
    rcases hx_rg with ⟨k, rfl⟩
    have hlt1 : (⟨i.1, by omega⟩ : Fin X.card) < k := (pts.lt_iff_lt).mp hx.1
    have hlt2 : k < (⟨i.1 + 1, by omega⟩ : Fin X.card) := (pts.lt_iff_lt).mp hx.2
    simp only [Fin.lt_def] at hlt1 hlt2
    omega
  · intro x hx
    let pts : Fin X.card ↪o ℝ := X.orderEmbOfFin rfl
    by_cases hxX : x ∈ X
    · exact Or.inl hxX
    · right
      have hrg := Finset.range_orderEmbOfFin X rfl
      have h0_rg : (0 : ℝ) ∈ Set.range pts := by rw [hrg]; exact h0
      have h1_rg : (1 : ℝ) ∈ Set.range pts := by rw [hrg]; exact h1
      rcases h0_rg with ⟨k0, hk0⟩
      rcases h1_rg with ⟨k1, hk1⟩
      have hpts0 : pts ⟨0, by omega⟩ = 0 := by
        have hle1 : pts ⟨0, by omega⟩ ≤ pts k0 := pts.monotone (Nat.zero_le k0.1)
        have hle2 : 0 ≤ pts ⟨0, by omega⟩ := (hsub _ (Finset.orderEmbOfFin_mem X rfl _)).1
        linarith
      have hpts1 : pts ⟨X.card - 1, by omega⟩ = 1 := by
        have hle1 : pts k1 ≤ pts ⟨X.card - 1, by omega⟩ :=
          pts.monotone (show k1.1 ≤ X.card - 1 by omega)
        have hle2 : pts ⟨X.card - 1, by omega⟩ ≤ 1 := (hsub _ (Finset.orderEmbOfFin_mem X rfl _)).2
        linarith
      have hx0 : 0 < x := lt_of_le_of_ne hx.1 (fun h => hxX (h ▸ h0))
      have hx1 : x < 1 := lt_of_le_of_ne hx.2 (fun h => hxX (h ▸ h1))
      let Slt : Finset (Fin X.card) := Finset.univ.filter (fun j => pts j < x)
      have hne : Slt.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
      let jmax := Slt.max' hne
      have hjmax_lt : pts jmax < x := (Finset.mem_filter.mp (Finset.max'_mem Slt hne)).2
      have hjmax_bound : jmax.1 < X.card - 1 := by
        by_contra hge
        have hjlt := jmax.2
        have hjeq : jmax = ⟨X.card - 1, by omega⟩ := by
          apply Fin.ext
          change jmax.1 = X.card - 1
          omega
        rw [hjeq, hpts1] at hjmax_lt
        linarith
      refine ⟨⟨jmax.1, hjmax_bound⟩, hjmax_lt, ?_⟩
      have hnot_lt : ¬ pts ⟨jmax.1 + 1, by omega⟩ < x := by
        intro hlt
        have hmem : (⟨jmax.1 + 1, by omega⟩ : Fin X.card) ∈ Slt :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hle := Finset.le_max' Slt _ hmem
        simp only [Fin.le_def] at hle
        omega
      have hne_eq : pts ⟨jmax.1 + 1, by omega⟩ ≠ x := fun heq =>
        hxX (heq ▸ Finset.orderEmbOfFin_mem X rfl _)
      exact lt_of_le_of_ne (le_of_not_gt hnot_lt) hne_eq.symm

private noncomputable def bezoutBudget (d r : ℕ) : ℕ :=
  (2 * r + 5) * ((d + (2 * r + 1) * d + 1) * max d ((2 * r + 1) * d)) + 2

private noncomputable def irredChartBound (d r : ℕ) : ℕ :=
  max (3 * d) (bezoutBudget d r * d + bezoutBudget d r * (d * (4 * ygScale r + 1)))

private lemma isGoodCover_irreducible {d r : ℕ} (hdpos : 1 ≤ d) (hr : 1 ≤ r)
    (p : PlanePolynomial) (hp : Irreducible p) (hd : p.totalDegree ≤ d) :
    IsGoodCover r (unitCurve p) (irredChartBound d r) := by
  classical
  by_cases hpy0 : MvPolynomial.pderiv 1 p = 0
  · exact isGoodCover_mono (isGoodCover_of_pderiv1_eq_zero p hp.ne_zero hd hpy0) (le_max_left _ _)
  by_cases hpx0 : MvPolynomial.pderiv 0 p = 0
  · exact isGoodCover_mono (isGoodCover_of_pderiv0_eq_zero p hp.ne_zero hd hpx0) (le_max_left _ _)
  let Lbase : List PlanePolynomial :=
    [MvPolynomial.X 1,
     MvPolynomial.X 1 - 1,
     MvPolynomial.pderiv 1 p,
     MvPolynomial.pderiv 0 p + MvPolynomial.pderiv 1 p,
     MvPolynomial.pderiv 0 p - MvPolynomial.pderiv 1 p]
  let Lq : List PlanePolynomial := (List.range r).map (fun i => derivPoly p (i + 2))
  let Lqs : List PlanePolynomial := (List.range r).map (fun i => derivPolySwap p (i + 2))
  let Lcrit : List PlanePolynomial := Lbase ++ Lq ++ Lqs
  have hLlen : Lcrit.length = 2 * r + 5 := by
    simp only [Lcrit, Lbase, Lq, Lqs, List.length_append, List.length_cons, List.length_nil,
      List.length_map, List.length_range]
    omega
  let kmax : ℕ := (2 * r + 1) * d
  have hLdeg : ∀ q ∈ Lcrit, q.totalDegree ≤ kmax := by
    intro q hq
    have hdk : d ≤ kmax := by
      simp only [kmax]
      exact Nat.le_mul_of_pos_left d (by omega)
    simp only [Lcrit, List.mem_append] at hq
    rcases hq with (hb | hqq) | hqqs
    · simp only [Lbase, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact (MvPolynomial.totalDegree_X (1 : Fin 2)).le.trans (hdpos.trans hdk)
      · calc
          (MvPolynomial.X (1 : Fin 2) - 1 : PlanePolynomial).totalDegree
              ≤ max (MvPolynomial.X (1 : Fin 2) : PlanePolynomial).totalDegree
                  (1 : PlanePolynomial).totalDegree := MvPolynomial.totalDegree_sub _ _
          _ ≤ 1 := by
            rw [MvPolynomial.totalDegree_X, show (1 : PlanePolynomial) = MvPolynomial.C 1 from rfl,
              MvPolynomial.totalDegree_C]
            simp
          _ ≤ kmax := hdpos.trans hdk
      · exact (totalDegree_pderiv_le 1 p).trans (hd.trans hdk)
      · exact (MvPolynomial.totalDegree_add _ _).trans (max_le
          ((totalDegree_pderiv_le 0 p).trans (hd.trans hdk))
          ((totalDegree_pderiv_le 1 p).trans (hd.trans hdk)))
      · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
          ((totalDegree_pderiv_le 0 p).trans (hd.trans hdk))
          ((totalDegree_pderiv_le 1 p).trans (hd.trans hdk)))
    · simp only [Lq, List.mem_map, List.mem_range] at hqq
      rcases hqq with ⟨i, hi, rfl⟩
      calc
        (derivPoly p (i + 2)).totalDegree ≤ (2 * (i + 2) - 1) * d :=
          totalDegree_derivPoly_le p d hd (i + 2) (by omega)
        _ ≤ (2 * r + 1) * d := Nat.mul_le_mul_right d (by omega)
    · simp only [Lqs, List.mem_map, List.mem_range] at hqqs
      rcases hqqs with ⟨i, hi, rfl⟩
      calc
        (derivPolySwap p (i + 2)).totalDegree ≤ (2 * (i + 2) - 1) * d :=
          totalDegree_derivPolySwap_le p d hd (i + 2) (by omega)
        _ ≤ (2 * r + 1) * d := Nat.mul_le_mul_right d (by omega)
  obtain ⟨Xcrit, hXcrit_card, hXcrit⟩ := bezout_x_bound_list d kmax p hp hd Lcrit hLdeg
  let Xbad : Finset ℝ := (Xcrit ∪ {0, 1}).filter (fun x => 0 ≤ x ∧ x ≤ 1)
  have hXbad_card : Xbad.card ≤ bezoutBudget d r := by
    calc
      Xbad.card ≤ (Xcrit ∪ {0, 1}).card := Finset.card_filter_le _ _
      _ ≤ Xcrit.card + ({(0 : ℝ), 1} : Finset ℝ).card := Finset.card_union_le _ _
      _ ≤ Lcrit.length * ((d + kmax + 1) * max d kmax) + 2 := by
        have h2 : ({(0 : ℝ), 1} : Finset ℝ).card ≤ 2 := Finset.card_le_two
        exact Nat.add_le_add hXcrit_card h2
      _ = bezoutBudget d r := by rw [hLlen]; rfl
  have h0_mem : (0 : ℝ) ∈ Xbad := Finset.mem_filter.mpr
    ⟨Finset.mem_union_right _ (by simp), ⟨le_rfl, zero_le_one⟩⟩
  have h1_mem : (1 : ℝ) ∈ Xbad := Finset.mem_filter.mpr
    ⟨Finset.mem_union_right _ (by simp), ⟨zero_le_one, le_rfl⟩⟩
  have hsub01 : ∀ x ∈ Xbad, 0 ≤ x ∧ x ≤ 1 := fun x hx => (Finset.mem_filter.mp hx).2
  obtain ⟨hcard2, hintervals, hcover01⟩ := interval_partition_of_finset Xbad h0_mem h1_mem hsub01
  let pts : Fin Xbad.card ↪o ℝ := Xbad.orderEmbOfFin rfl
  let Sbad : Set Point := {z ∈ unitCurve p | z 0 ∈ Xbad}
  let Sopen : Fin (Xbad.card - 1) → Set Point := fun i =>
    {z ∈ unitCurve p | z 0 ∈ Set.Ioo (pts ⟨i.1, by omega⟩) (pts ⟨i.1 + 1, by omega⟩)}
  have huc_split : unitCurve p = Sbad ∪ ⋃ i ∈ (Finset.univ : Finset (Fin (Xbad.card - 1))), Sopen i := by
    ext z
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Sbad, Sopen,
      Set.mem_ofPred_eq]
    constructor
    · intro hz
      have hz0 : z 0 ∈ Set.Icc (0 : ℝ) 1 := by
        have := hz.1 0; simpa using this
      rcases hcover01 (z 0) hz0 with hbad | ⟨i, hi⟩
      · exact Or.inl ⟨hz, hbad⟩
      · exact Or.inr ⟨i, hz, hi⟩
    · rintro (⟨hz, _⟩ | ⟨i, hz, _⟩) <;> exact hz
  have hcov_bad : IsGoodCover r Sbad (bezoutBudget d r * d) := by
    let Fbad : Finset Point := Xbad.biUnion (fun x₀ =>
      (((asPolyY p).map (Polynomial.evalRingHom x₀)).roots.toFinset).image (fun y => ![x₀, y]))
    apply isGoodCover_of_subset_finset (F := Fbad)
    · intro z hz; exact hz.1.1
    · intro z hz
      simp only [Fbad, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image, Multiset.mem_toFinset]
      refine ⟨z 0, hz.2, z 1, ?_, by funext c; fin_cases c <;> rfl⟩
      rw [Polynomial.mem_roots (sliceY_ne_zero hp hpy0 (z 0)), Polynomial.IsRoot.def, eval_asPolyY]
      exact hz.1.2
    · calc
        Fbad.card ≤ ∑ x₀ ∈ Xbad,
            ((((asPolyY p).map (Polynomial.evalRingHom x₀)).roots.toFinset).image
              (fun y => ![x₀, y])).card := Finset.card_biUnion_le
        _ ≤ ∑ _x₀ ∈ Xbad, d := Finset.sum_le_sum fun x₀ _ => by
          calc
            _ ≤ (((asPolyY p).map (Polynomial.evalRingHom x₀)).roots.toFinset).card :=
              Finset.card_image_le
            _ ≤ ((asPolyY p).map (Polynomial.evalRingHom x₀)).roots.card := Multiset.toFinset_card_le _
            _ ≤ ((asPolyY p).map (Polynomial.evalRingHom x₀)).natDegree := Polynomial.card_roots' _
            _ ≤ (asPolyY p).natDegree := Polynomial.natDegree_map_le
            _ ≤ p.totalDegree := natDegree_asPolyY_le p
            _ ≤ d := hd
        _ = Xbad.card * d := by simp
        _ ≤ bezoutBudget d r * d := Nat.mul_le_mul_right d hXbad_card
  have hnot_crit : ∀ (i : Fin (Xbad.card - 1)) (q : PlanePolynomial),
      q ∈ Lcrit → ¬ p ∣ q →
      ∀ (x y : ℝ), x ∈ Set.Ioo (pts ⟨i.1, by omega⟩) (pts ⟨i.1 + 1, by omega⟩) →
        MvPolynomial.eval ![x, y] p = 0 → MvPolynomial.eval ![x, y] q ≠ 0 := by
    intro i q hqL hnd x y hx hpx hqx
    have hx_in : x ∈ Xcrit := by
      have := hXcrit q hqL hnd ![x, y] hpx hqx
      simpa using this
    have hi_prop := hintervals i
    have hx01 : 0 ≤ x ∧ x ≤ 1 := ⟨by linarith [hi_prop.1, hx.1], by linarith [hi_prop.2.2.1, hx.2]⟩
    have hx_bad : x ∈ Xbad := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hx_in, hx01⟩
    exact hi_prop.2.2.2 x hx hx_bad
  have hcov_open : ∀ i ∈ (Finset.univ : Finset (Fin (Xbad.card - 1))),
      IsGoodCover r (Sopen i) (d * (4 * ygScale r + 1)) := by
    intro i _
    have hi_prop := hintervals i
    set a := pts ⟨i.1, by omega⟩
    set b := pts ⟨i.1 + 1, by omega⟩
    have ha0 : 0 ≤ a := hi_prop.1
    have hab : a < b := hi_prop.2.1
    have hb1 : b ≤ 1 := hi_prop.2.2.1
    have hnd_X1 : ¬ p ∣ MvPolynomial.X 1 := by
      have := not_dvd_X_sub_C hp hpx0 hpy0 1 0
      simpa using this
    have hnd_X1m1 : ¬ p ∣ (MvPolynomial.X 1 - 1) := by
      have := not_dvd_X_sub_C hp hpx0 hpy0 1 1
      simpa [map_one] using this
    have hnd_py : ¬ p ∣ MvPolynomial.pderiv 1 p := not_dvd_pderiv 1 p hpy0
    have h0_nz : ∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, 0] p ≠ 0 := fun x hx hpx =>
      hnot_crit i (MvPolynomial.X 1) (by simp [Lcrit, Lbase]) hnd_X1 x 0 hx hpx (by simp)
    have h1_nz : ∀ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, 1] p ≠ 0 := fun x hx hpx =>
      hnot_crit i (MvPolynomial.X 1 - 1) (by simp [Lcrit, Lbase]) hnd_X1m1 x 1 hx hpx (by simp)
    have hpy_nz_on : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        MvPolynomial.eval ![x, y] p = 0 → MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 1 p) ≠ 0 :=
      fun x hx y _ hpx =>
        hnot_crit i (MvPolynomial.pderiv 1 p) (by simp [Lcrit, Lbase]) hnd_py x y hx hpx
    obtain ⟨s, f, hs_le, hSopen_eq, hf_prop⟩ :=
      exists_root_branches_on_Ioo hp hd hpy0 ha0 hab hb1 h0_nz h1_nz hpy_nz_on
    have hSopen_fin : Sopen i = ⋃ j ∈ (Finset.univ : Finset (Fin s)),
        (fun x => ![x, f j x]) '' Set.Ioo a b := by
      change {z ∈ unitCurve p | z 0 ∈ Set.Ioo a b} = _
      rw [hSopen_eq]
      ext z; simp
    rw [hSopen_fin]
    have hcov_branches := isGoodCover_biUnion_finset (r := r) (Finset.univ : Finset (Fin s))
      (fun j => (fun x => ![x, f j x]) '' Set.Ioo a b) (fun _ => 4 * ygScale r + 1) fun j _ => by
        apply isGoodCover_smooth_branch_with_crit hr ha0 hab hb1 (hf_prop j).1 (hf_prop j).2.1
          (hf_prop j).2.2
        · intro x hx
          exact hpy_nz_on x hx (f j x) (Set.Ioo_subset_Icc_self ((hf_prop j).2.1 x hx))
            ((hf_prop j).2.2 x hx)
        · by_cases hdvd : p ∣ (MvPolynomial.pderiv 0 p + MvPolynomial.pderiv 1 p)
          · exact Or.inl hdvd
          · exact Or.inr fun x hx =>
              hnot_crit i _ (by simp [Lcrit, Lbase]) hdvd x (f j x) hx ((hf_prop j).2.2 x hx)
        · by_cases hdvd : p ∣ (MvPolynomial.pderiv 0 p - MvPolynomial.pderiv 1 p)
          · exact Or.inl hdvd
          · exact Or.inr fun x hx =>
              hnot_crit i _ (by simp [Lcrit, Lbase]) hdvd x (f j x) hx ((hf_prop j).2.2 x hx)
        · intro k hk2 hkr1
          by_cases hdvd : p ∣ derivPoly p k
          · exact Or.inl hdvd
          · refine Or.inr fun x hx =>
              hnot_crit i (derivPoly p k) ?_ hdvd x (f j x) hx ((hf_prop j).2.2 x hx)
            simp only [Lcrit, Lq, List.mem_append, List.mem_map, List.mem_range]
            left; right
            exact ⟨k - 2, by omega, by congr 1; omega⟩
        · intro k hk2 hkr1
          by_cases hdvd : p ∣ derivPolySwap p k
          · exact Or.inl hdvd
          · refine Or.inr fun x hx =>
              hnot_crit i (derivPolySwap p k) ?_ hdvd x (f j x) hx ((hf_prop j).2.2 x hx)
            simp only [Lcrit, Lqs, List.mem_append, List.mem_map, List.mem_range]
            right
            exact ⟨k - 2, by omega, by congr 1; omega⟩
    refine isGoodCover_mono hcov_branches ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hs_le
  have hcov_all_open := isGoodCover_biUnion_finset (r := r)
    (Finset.univ : Finset (Fin (Xbad.card - 1))) Sopen (fun _ => d * (4 * ygScale r + 1)) hcov_open
  rw [huc_split]
  refine isGoodCover_mono (isGoodCover_union hcov_bad hcov_all_open) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hle1 : (Xbad.card - 1) * (d * (4 * ygScale r + 1)) ≤
      bezoutBudget d r * (d * (4 * ygScale r + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  exact (Nat.add_le_add_left hle1 _).trans (le_max_right _ _)

end OMA.Mo333673H1

theorem OMA.solution : OMA.R_mo_333673_R1.H1 := by
  intro d r hdpos
  let r' : ℕ := max r 1
  have hr' : 1 ≤ r' := le_max_right r 1
  have hrr' : r ≤ r' := le_max_left r 1
  refine ⟨d * OMA.Mo333673H1.irredChartBound d r', ?_⟩
  intro p hp0 hpd
  obtain ⟨L, hLlen, hLmem, hLcov⟩ := OMA.Mo333673H1.exists_irreducible_factors d p hp0 hpd
  have hcov_r' : OMA.Mo333673H1.IsGoodCover r' (OMA.S_mo_333673.unitCurve p)
      (d * OMA.Mo333673H1.irredChartBound d r') := by
    rw [hLcov]
    have hcovL := OMA.Mo333673H1.isGoodCover_biUnion_list (r := r') L OMA.S_mo_333673.unitCurve
      (OMA.Mo333673H1.irredChartBound d r') fun q hq => by
        rcases hLmem q hq with ⟨hq_irr, _, hq_deg⟩
        exact OMA.Mo333673H1.isGoodCover_irreducible hdpos hr' q hq_irr (hq_deg.trans hpd)
    exact OMA.Mo333673H1.isGoodCover_mono hcovL (Nat.mul_le_mul_right _ (hLlen.trans hpd))
  exact OMA.Mo333673H1.isGoodCover_mono_order hrr' hcov_r'
