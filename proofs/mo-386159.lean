import OMAStatements.S_mo_386159

namespace OMA.P_mo_386159

private def myProj (u x : ℝ × ℝ) : ℝ :=
  u.1 * x.1 + u.2 * x.2

private def myValidPairs {n : ℕ} (d : ℝ) (u : Fin n → ℝ × ℝ) (a : Fin n → ℝ) : Prop :=
  (∀ i, (u i).1 ^ 2 + (u i).2 ^ 2 = 1 ∧ -1 < a i ∧ a i + d < 1) ∧
  Pairwise (fun i j => (u i, a i) ≠ (u j, a j) ∧
    (u i, a i) ≠ (-u j, -(a j + d)))

private noncomputable def myRegionCount {n : ℕ} (d : ℝ) (u : Fin n → ℝ × ℝ)
    (a : Fin n → ℝ) : ℕ :=
  {s : Fin n → Fin 3 | (∃ i, s i = 1) ∧
    ∃ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 < 1 ∧
      ∀ i, (s i = 0 ∧ myProj (u i) x < a i) ∨
        (s i = 1 ∧ a i < myProj (u i) x ∧ myProj (u i) x < a i + d) ∨
        (s i = 2 ∧ a i + d < myProj (u i) x)}.ncard

private def evalLine (l : ℝ × ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  l.1 * x.1 + l.2.1 * x.2 - l.2.2

private def paramLine (l : ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (l.2.2 * l.1 - t * l.2.1, l.2.2 * l.2.1 + t * l.1)

private def isUnitChord (l : ℝ × ℝ × ℝ) : Prop :=
  l.1 ^ 2 + l.2.1 ^ 2 = 1 ∧ |l.2.2| < 1

private def diskSignSet {m : ℕ} (L : Fin m → ℝ × ℝ × ℝ) : Set (Fin m → Bool) :=
  {σ | ∃ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 < 1 ∧
    ∀ k, if σ k then 0 < evalLine (L k) x else evalLine (L k) x < 0}

private def interInDisk {m : ℕ} (L : Fin m → ℝ × ℝ × ℝ) (p q : Fin m) : Prop :=
  ∃ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 < 1 ∧ evalLine (L p) x = 0 ∧ evalLine (L q) x = 0

private lemma paramLine_eval {l : ℝ × ℝ × ℝ} (hl : l.1 ^ 2 + l.2.1 ^ 2 = 1) (t : ℝ) :
    evalLine l (paramLine l t) = 0 := by
  simp only [evalLine, paramLine]
  linear_combination l.2.2 * hl

private lemma paramLine_norm_sq {l : ℝ × ℝ × ℝ} (hl : l.1 ^ 2 + l.2.1 ^ 2 = 1) (t : ℝ) :
    (paramLine l t).1 ^ 2 + (paramLine l t).2 ^ 2 = l.2.2 ^ 2 + t ^ 2 := by
  simp only [paramLine]
  linear_combination (l.2.2 ^ 2 + t ^ 2) * hl

private lemma exists_param_of_eval_zero {l : ℝ × ℝ × ℝ} (hl : l.1 ^ 2 + l.2.1 ^ 2 = 1)
    {x : ℝ × ℝ} (hx : evalLine l x = 0) :
    ∃ t : ℝ, paramLine l t = x := by
  refine ⟨l.1 * x.2 - l.2.1 * x.1, Prod.ext ?_ ?_⟩
  · simp only [paramLine]
    have hx' : l.1 * x.1 + l.2.1 * x.2 = l.2.2 := by dsimp [evalLine] at hx; linarith
    linear_combination -l.1 * hx' + x.1 * hl
  · simp only [paramLine]
    have hx' : l.1 * x.1 + l.2.1 * x.2 = l.2.2 := by dsimp [evalLine] at hx; linarith
    linear_combination -l.2.1 * hx' + x.2 * hl

private lemma affine_root_unique {α β t₁ t₂ : ℝ} (h1 : α * t₁ + β = 0) (h2 : α * t₂ + β = 0)
    (hα : α ≠ 0) : t₁ = t₂ := by
  have : α * (t₁ - t₂) = 0 := by linarith
  have := (mul_eq_zero.mp this).resolve_left hα
  linarith

private lemma affine_same_sign_of_no_root {α β t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hno : ∀ r : ℝ, t₁ ≤ r → r ≤ t₂ → α * r + β ≠ 0) :
    (0 < α * t₁ + β ↔ 0 < α * t₂ + β) ∧ (α * t₁ + β < 0 ↔ α * t₂ + β < 0) := by
  have h1 : α * t₁ + β ≠ 0 := hno t₁ le_rfl ht
  have h2 : α * t₂ + β ≠ 0 := hno t₂ ht le_rfl
  have hprod : 0 < (α * t₁ + β) * (α * t₂ + β) := by
    by_contra hle
    push_neg at hle
    have hneg : (α * t₁ + β) * (α * t₂ + β) < 0 := lt_of_le_of_ne hle (mul_ne_zero h1 h2)
    have hdiff : (α * t₂ + β) - (α * t₁ + β) ≠ 0 := by
      intro heq
      have : (α * t₁ + β) = (α * t₂ + β) := by linarith
      rw [this] at hneg
      nlinarith [sq_nonneg (α * t₂ + β)]
    let lam : ℝ := -(α * t₁ + β) / ((α * t₂ + β) - (α * t₁ + β))
    have hlam0 : 0 ≤ lam := by
      dsimp [lam]
      rcases lt_or_gt_of_ne h1 with h1n | h1p
      · have h2p : 0 < α * t₂ + β := by nlinarith
        exact div_nonneg (by linarith) (by linarith)
      · have h2n : α * t₂ + β < 0 := by nlinarith
        exact div_nonneg_of_nonpos (by linarith) (by linarith)
    have hlam1 : lam ≤ 1 := by
      dsimp [lam]
      rcases lt_or_gt_of_ne h1 with h1n | h1p
      · have h2p : 0 < α * t₂ + β := by nlinarith
        rw [div_le_one (by linarith)]; linarith
      · have h2n : α * t₂ + β < 0 := by nlinarith
        rw [div_le_iff_of_neg (by linarith)]; linarith
    let r : ℝ := (1 - lam) * t₁ + lam * t₂
    have hr1 : t₁ ≤ r := by dsimp [r]; nlinarith
    have hr2 : r ≤ t₂ := by dsimp [r]; nlinarith
    have hzero : α * r + β = 0 := by
      have : α * r + β = (1 - lam) * (α * t₁ + β) + lam * (α * t₂ + β) := by dsimp [r]; ring
      rw [this]; dsimp [lam]; field_simp [hdiff]; ring
    exact hno r hr1 hr2 hzero
  constructor <;> constructor <;> intro h <;> nlinarith

private lemma eval_paramLine_affine (lp l : ℝ × ℝ × ℝ) (t : ℝ) :
    evalLine lp (paramLine l t) =
      (lp.2.1 * l.1 - lp.1 * l.2.1) * t + (lp.1 * l.2.2 * l.1 + lp.2.1 * l.2.2 * l.2.1 - lp.2.2) := by
  simp only [evalLine, paramLine]; ring

private lemma ncard_diskSignSet_le :
    ∀ (m : ℕ) (L : Fin m → ℝ × ℝ × ℝ), (∀ k, isUnitChord (L k)) →
      (diskSignSet L).ncard ≤
        1 + m + {pq : Fin m × Fin m | pq.1.1 < pq.2.1 ∧ interInDisk L pq.1 pq.2}.ncard
  | 0, L, _ => by
    have hle : (diskSignSet L).ncard ≤ Fintype.card (Fin 0 → Bool) := by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    have h1 : Fintype.card (Fin 0 → Bool) = 1 := by decide
    rw [h1] at hle
    omega
  | m + 1, L, hL => by
    classical
    let L' : Fin m → ℝ × ℝ × ℝ := fun k => L k.castSucc
    let l := L (Fin.last m)
    have hl := hL (Fin.last m)
    have hL' : ∀ k, isUnitChord (L' k) := fun k => hL k.castSucc
    have ih := ncard_diskSignSet_le m L' hL'
    let S := diskSignSet L
    let S' := diskSignSet L'
    let splitSet : Set (Fin m → Bool) :=
      {τ | Fin.snoc τ false ∈ S ∧ Fin.snoc τ true ∈ S}
    have hcard_split : S.ncard ≤ S'.ncard + splitSet.ncard := by
      let S_f : Set (Fin m → Bool) := {τ | Fin.snoc τ false ∈ S}
      let S_t : Set (Fin m → Bool) := {τ | Fin.snoc τ true ∈ S}
      have hsub_f : S_f ⊆ S' := by
        rintro τ ⟨x, hx, hsig⟩
        exact ⟨x, hx, fun k => by simpa [Fin.snoc_castSucc] using hsig k.castSucc⟩
      have hsub_t : S_t ⊆ S' := by
        rintro τ ⟨x, hx, hsig⟩
        exact ⟨x, hx, fun k => by simpa [Fin.snoc_castSucc] using hsig k.castSucc⟩
      have hpart : S.ncard = S_f.ncard + S_t.ncard := by
        let Sf' : Set (Fin (m + 1) → Bool) := {σ ∈ S | σ (Fin.last m) = false}
        let St' : Set (Fin (m + 1) → Bool) := {σ ∈ S | σ (Fin.last m) = true}
        have hun : S = Sf' ∪ St' := by
          ext σ; simp only [Sf', St', Set.mem_union, Set.mem_setOf_eq]
          cases h : σ (Fin.last m) <;> simp [h]
        have hdisj : Disjoint Sf' St' := Set.disjoint_left.mpr fun σ h1 h2 => by
          have := h1.2.symm.trans h2.2; simp at this
        have heqf : Sf'.ncard = S_f.ncard := by
          have hbij : Set.BijOn (fun τ => Fin.snoc τ false) S_f Sf' := by
            refine ⟨fun τ hτ => ⟨hτ, by simp⟩,
              fun τ₁ _ τ₂ _ h => by ext k; simpa [Fin.snoc_castSucc] using congrFun h k.castSucc,
              fun σ ⟨hσ, hlast⟩ => ⟨fun k => σ k.castSucc, ?_, ?_⟩⟩
            · have heq : Fin.snoc (fun k => σ k.castSucc) false = σ := by
                ext k; refine Fin.lastCases ?_ (fun j => by simp) k; simp [hlast]
              simpa [S_f, heq] using hσ
            · ext k; refine Fin.lastCases ?_ (fun j => by simp) k; simp [hlast]
          exact (hbij.ncard_eq).symm
        have heqt : St'.ncard = S_t.ncard := by
          have hbij : Set.BijOn (fun τ => Fin.snoc τ true) S_t St' := by
            refine ⟨fun τ hτ => ⟨hτ, by simp⟩,
              fun τ₁ _ τ₂ _ h => by ext k; simpa [Fin.snoc_castSucc] using congrFun h k.castSucc,
              fun σ ⟨hσ, hlast⟩ => ⟨fun k => σ k.castSucc, ?_, ?_⟩⟩
            · have heq : Fin.snoc (fun k => σ k.castSucc) true = σ := by
                ext k; refine Fin.lastCases ?_ (fun j => by simp) k; simp [hlast]
              simpa [S_t, heq] using hσ
            · ext k; refine Fin.lastCases ?_ (fun j => by simp) k; simp [hlast]
          exact (hbij.ncard_eq).symm
        rw [hun, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), heqf, heqt]
      have hinc : (S_f ∪ S_t).ncard + (S_f ∩ S_t).ncard = S_f.ncard + S_t.ncard :=
        Set.ncard_union_add_ncard_inter S_f S_t (Set.toFinite _) (Set.toFinite _)
      have hun_le : (S_f ∪ S_t).ncard ≤ S'.ncard :=
        Set.ncard_le_ncard (Set.union_subset hsub_f hsub_t) (Set.toFinite _)
      have hinter_eq : S_f ∩ S_t = splitSet := rfl
      rw [hinter_eq] at hinc
      omega
    have hsplit_le : splitSet.ncard ≤ 1 + {k : Fin m | interInDisk L k.castSucc (Fin.last m)}.ncard := by
      let K : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => interInDisk L k.castSucc (Fin.last m))
      have hK_card : K.card = {k : Fin m | interInDisk L k.castSucc (Fin.last m)}.ncard := by
        rw [← Set.ncard_coe_finset K]; congr 1; ext k; simp [K]
      rw [← hK_card]
      by_cases hpar : ∃ k : Fin m, (L' k).2.1 * l.1 - (L' k).1 * l.2.1 = 0 ∧
          (L' k).1 * l.2.2 * l.1 + (L' k).2.1 * l.2.2 * l.2.1 - (L' k).2.2 = 0
      · have hempty : splitSet = ∅ := by
          ext τ; simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨x₀, hx₀, hsig₀⟩, ⟨x₁, hx₁, hsig₁⟩⟩
          have hv₀ : evalLine l x₀ < 0 := by simpa using hsig₀ (Fin.last m)
          have hv₁ : 0 < evalLine l x₁ := by simpa using hsig₁ (Fin.last m)
          let lam : ℝ := -evalLine l x₀ / (evalLine l x₁ - evalLine l x₀)
          have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
          have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          let z : ℝ × ℝ := ((1 - lam) * x₀.1 + lam * x₁.1, (1 - lam) * x₀.2 + lam * x₁.2)
          have hz_l : evalLine l z = 0 := by
            have : evalLine l z = (1 - lam) * evalLine l x₀ + lam * evalLine l x₁ := by
              simp only [evalLine, z]; ring
            rw [this]; dsimp [lam]; field_simp [(show evalLine l x₁ - evalLine l x₀ ≠ 0 by linarith)]; ring
          obtain ⟨t, ht⟩ := exists_param_of_eval_zero hl.1 hz_l
          obtain ⟨k, hα, hβ⟩ := hpar
          have hkz : evalLine (L' k) z = 0 := by
            rw [← ht, eval_paramLine_affine, hα, hβ]; ring
          have hk0 := hsig₀ k.castSucc
          have hk1 := hsig₁ k.castSucc
          simp only [Fin.snoc_castSucc] at hk0 hk1
          have hlin : evalLine (L' k) z = (1 - lam) * evalLine (L' k) x₀ + lam * evalLine (L' k) x₁ := by
            simp only [evalLine, z]; ring
          cases htk : τ k <;> simp [htk] at hk0 hk1
          · have : evalLine (L' k) z < 0 := by rw [hlin]; nlinarith
            linarith
          · have : 0 < evalLine (L' k) z := by rw [hlin]; nlinarith
            linarith
        rw [hempty, Set.ncard_empty]; omega
      · push_neg at hpar
        let rootOf (k : Fin m) : ℝ :=
          -((L' k).1 * l.2.2 * l.1 + (L' k).2.1 * l.2.2 * l.2.1 - (L' k).2.2) /
            ((L' k).2.1 * l.1 - (L' k).1 * l.2.1)
        let R : Finset ℝ := K.image rootOf
        have hR_card : R.card ≤ K.card := Finset.card_image_le
        have hex_t : ∀ τ ∈ splitSet, ∃ t : ℝ,
            (paramLine l t).1 ^ 2 + (paramLine l t).2 ^ 2 < 1 ∧
            ∀ k : Fin m, if τ k then 0 < evalLine (L' k) (paramLine l t)
              else evalLine (L' k) (paramLine l t) < 0 := by
          rintro τ ⟨⟨x₀, hx₀, hsig₀⟩, ⟨x₁, hx₁, hsig₁⟩⟩
          have hv₀ : evalLine l x₀ < 0 := by simpa using hsig₀ (Fin.last m)
          have hv₁ : 0 < evalLine l x₁ := by simpa using hsig₁ (Fin.last m)
          let lam : ℝ := -evalLine l x₀ / (evalLine l x₁ - evalLine l x₀)
          have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
          have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          let z : ℝ × ℝ := ((1 - lam) * x₀.1 + lam * x₁.1, (1 - lam) * x₀.2 + lam * x₁.2)
          have hz_disk : z.1 ^ 2 + z.2 ^ 2 < 1 := by
            have hconv : z.1 ^ 2 + z.2 ^ 2 = (1 - lam) * (x₀.1 ^ 2 + x₀.2 ^ 2) +
                lam * (x₁.1 ^ 2 + x₁.2 ^ 2) - lam * (1 - lam) * ((x₀.1 - x₁.1) ^ 2 + (x₀.2 - x₁.2) ^ 2) := by
              simp only [z]; ring
            have hnn : 0 ≤ lam * (1 - lam) * ((x₀.1 - x₁.1) ^ 2 + (x₀.2 - x₁.2) ^ 2) :=
              mul_nonneg (mul_nonneg hlam0.le (by linarith)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
            nlinarith
          have hz_l : evalLine l z = 0 := by
            have : evalLine l z = (1 - lam) * evalLine l x₀ + lam * evalLine l x₁ := by
              simp only [evalLine, z]; ring
            rw [this]; dsimp [lam]; field_simp [(show evalLine l x₁ - evalLine l x₀ ≠ 0 by linarith)]; ring
          obtain ⟨t, ht⟩ := exists_param_of_eval_zero hl.1 hz_l
          refine ⟨t, ht ▸ hz_disk, fun k => ?_⟩
          rw [ht]
          have hlin : evalLine (L' k) z = (1 - lam) * evalLine (L' k) x₀ + lam * evalLine (L' k) x₁ := by
            simp only [evalLine, z]; ring
          have hk0 := hsig₀ k.castSucc
          have hk1 := hsig₁ k.castSucc
          simp only [Fin.snoc_castSucc] at hk0 hk1
          cases htk : τ k <;> simp [htk] at hk0 hk1 ⊢ <;> rw [hlin] <;> nlinarith
        let pickT : (Fin m → Bool) → ℝ := fun τ =>
          if h : τ ∈ splitSet then (hex_t τ h).choose else 0
        let idx : (Fin m → Bool) → ℕ := fun τ => (R.filter (fun r => r < pickT τ)).card
        have hinj : Set.InjOn idx splitSet := by
          intro τ₁ hτ₁ τ₂ hτ₂ hcard_eq
          have ht₁ := (hex_t τ₁ hτ₁).choose_spec
          have ht₂ := (hex_t τ₂ hτ₂).choose_spec
          have hp₁ : pickT τ₁ = (hex_t τ₁ hτ₁).choose := dif_pos hτ₁
          have hp₂ : pickT τ₂ = (hex_t τ₂ hτ₂).choose := dif_pos hτ₂
          rw [← hp₁] at ht₁
          rw [← hp₂] at ht₂
          have h_order : ∀ (a b : Fin m → Bool),
              (paramLine l (pickT a)).1 ^ 2 + (paramLine l (pickT a)).2 ^ 2 < 1 →
              (∀ k, if a k then 0 < evalLine (L' k) (paramLine l (pickT a))
                else evalLine (L' k) (paramLine l (pickT a)) < 0) →
              (paramLine l (pickT b)).1 ^ 2 + (paramLine l (pickT b)).2 ^ 2 < 1 →
              (∀ k, if b k then 0 < evalLine (L' k) (paramLine l (pickT b))
                else evalLine (L' k) (paramLine l (pickT b)) < 0) →
              pickT a ≤ pickT b →
              (R.filter (fun r => r < pickT a)).card = (R.filter (fun r => r < pickT b)).card →
              a = b := by
            intro a b hda hsa hdb hsb hle hceq
            have hsub : R.filter (fun r => r < pickT a) ⊆ R.filter (fun r => r < pickT b) :=
              fun r hr => by simp only [Finset.mem_filter] at hr ⊢; exact ⟨hr.1, lt_of_lt_of_le hr.2 hle⟩
            have hfeq : R.filter (fun r => r < pickT a) = R.filter (fun r => r < pickT b) :=
              Finset.eq_of_subset_of_card_le hsub (le_of_eq hceq.symm)
            ext k
            have hno_root : ∀ r : ℝ, pickT a ≤ r → r ≤ pickT b →
                (L' k).2.1 * l.1 - (L' k).1 * l.2.1 ≠ 0 →
                ((L' k).2.1 * l.1 - (L' k).1 * l.2.1) * r +
                  ((L' k).1 * l.2.2 * l.1 + (L' k).2.1 * l.2.2 * l.2.1 - (L' k).2.2) ≠ 0 := by
              intro r hr1 hr2 hα hzero
              have hr_disk : (paramLine l r).1 ^ 2 + (paramLine l r).2 ^ 2 < 1 := by
                rw [paramLine_norm_sq hl.1] at hda hdb ⊢
                rcases le_total r 0 with hr0 | hr0 <;> nlinarith
              have hr_eval : evalLine (L' k) (paramLine l r) = 0 := by
                rw [eval_paramLine_affine]; exact hzero
              have hkK : k ∈ K := by
                simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨paramLine l r, hr_disk, hr_eval, paramLine_eval hl.1 r⟩
              have hr_eq : r = rootOf k := by
                dsimp [rootOf]; rw [eq_div_iff hα]; linarith
              have hrR : r ∈ R := hr_eq ▸ Finset.mem_image_of_mem rootOf hkK
              have hr_ne_a : r ≠ pickT a := by
                intro heq; subst heq
                have := hsa k; split_ifs at this <;> linarith
              have hr_ne_b : r ≠ pickT b := by
                intro heq; subst heq
                have := hsb k; split_ifs at this <;> linarith
              have hrb : r ∈ R.filter (fun s => s < pickT b) :=
                Finset.mem_filter.mpr ⟨hrR, lt_of_le_of_ne hr2 hr_ne_b⟩
              rw [← hfeq, Finset.mem_filter] at hrb
              linarith
            have hno : ∀ r : ℝ, pickT a ≤ r → r ≤ pickT b →
                ((L' k).2.1 * l.1 - (L' k).1 * l.2.1) * r +
                  ((L' k).1 * l.2.2 * l.1 + (L' k).2.1 * l.2.2 * l.2.1 - (L' k).2.2) ≠ 0 := by
              intro r hr1 hr2
              by_cases hα : (L' k).2.1 * l.1 - (L' k).1 * l.2.1 = 0
              · rw [hα, zero_mul, zero_add]; exact hpar k hα
              · exact hno_root r hr1 hr2 hα
            have hss := affine_same_sign_of_no_root hle hno
            rw [← eval_paramLine_affine, ← eval_paramLine_affine] at hss
            have hka := hsa k; have hkb := hsb k
            cases ha : a k <;> cases hb : b k <;> simp [ha, hb] at hka hkb ⊢
            · linarith [hss.1.mpr hkb]
            · linarith [hss.1.mp hka]
          rcases le_total (pickT τ₁) (pickT τ₂) with hle | hle
          · exact h_order τ₁ τ₂ ht₁.1 ht₁.2 ht₂.1 ht₂.2 hle hcard_eq
          · exact (h_order τ₂ τ₁ ht₂.1 ht₂.2 ht₁.1 ht₁.2 hle hcard_eq.symm).symm
        have hmaps : Set.MapsTo idx splitSet (Finset.range (R.card + 1) : Set ℕ) := by
          intro τ _
          simp only [Finset.mem_coe, Finset.mem_range, idx]
          exact Nat.lt_succ_of_le (Finset.card_filter_le _ _)
        have hle_fin := Set.ncard_le_ncard hmaps.image_subset (Finset.finite_toSet _)
        rw [Set.ncard_image_of_injOn hinj, Set.ncard_coe_finset, Finset.card_range] at hle_fin
        omega
    have hinter_split :
        {pq : Fin (m + 1) × Fin (m + 1) | pq.1.1 < pq.2.1 ∧ interInDisk L pq.1 pq.2}.ncard =
        {pq : Fin m × Fin m | pq.1.1 < pq.2.1 ∧ interInDisk L' pq.1 pq.2}.ncard +
        {k : Fin m | interInDisk L k.castSucc (Fin.last m)}.ncard := by
      let A : Set (Fin (m + 1) × Fin (m + 1)) :=
        {pq | pq.1.1 < pq.2.1 ∧ interInDisk L pq.1 pq.2 ∧ pq.2 ≠ Fin.last m}
      let B : Set (Fin (m + 1) × Fin (m + 1)) :=
        {pq | pq.1.1 < pq.2.1 ∧ interInDisk L pq.1 pq.2 ∧ pq.2 = Fin.last m}
      have hun : {pq : Fin (m + 1) × Fin (m + 1) | pq.1.1 < pq.2.1 ∧ interInDisk L pq.1 pq.2} = A ∪ B := by
        ext pq; simp only [A, B, Set.mem_union, Set.mem_setOf_eq]
        by_cases h : pq.2 = Fin.last m <;> simp [h]
      have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ h1 h2 => h1.2.2 h2.2.2
      have hA_eq : A.ncard = {pq : Fin m × Fin m | pq.1.1 < pq.2.1 ∧ interInDisk L' pq.1 pq.2}.ncard := by
        have hbij : Set.BijOn (fun pq : Fin m × Fin m => (pq.1.castSucc, pq.2.castSucc))
            {pq : Fin m × Fin m | pq.1.1 < pq.2.1 ∧ interInDisk L' pq.1 pq.2} A := by
          refine ⟨fun pq hpq => ⟨hpq.1, hpq.2, Fin.castSucc_ne_last pq.2⟩,
            fun pq₁ _ pq₂ _ h => by
              have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
              exact Prod.ext (Fin.castSucc_injective m h1) (Fin.castSucc_injective m h2),
            by
              rintro ⟨p', q'⟩ hpq
              obtain ⟨q, rfl⟩ := Fin.exists_castSucc_eq.mpr hpq.2.2
              have hp_ne : p' ≠ Fin.last m := fun h => by
                have hlt : p'.1 < q.castSucc.1 := hpq.1
                rw [h] at hlt
                exact absurd hlt (not_lt.mpr (Nat.le_of_lt q.2))
              obtain ⟨p, rfl⟩ := Fin.exists_castSucc_eq.mpr hp_ne
              exact ⟨(p, q), ⟨hpq.1, hpq.2.1⟩, rfl⟩⟩
        exact hbij.ncard_eq.symm
      have hB_eq : B.ncard = {k : Fin m | interInDisk L k.castSucc (Fin.last m)}.ncard := by
        have hbij : Set.BijOn (fun k : Fin m => (k.castSucc, Fin.last m))
            {k : Fin m | interInDisk L k.castSucc (Fin.last m)} B := by
          refine ⟨fun k hk => ⟨k.2, hk, rfl⟩,
            fun k₁ _ k₂ _ h => Fin.castSucc_injective m (congrArg Prod.fst h),
            by
              rintro ⟨p', q'⟩ hpq
              have hq_eq : q' = Fin.last m := hpq.2.2
              subst hq_eq
              have hp_ne : p' ≠ Fin.last m := fun h => by
                have hlt : p'.1 < (Fin.last m).1 := hpq.1
                rw [h] at hlt
                exact lt_irrefl _ hlt
              obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hp_ne
              exact ⟨k, hpq.2.1, rfl⟩⟩
        exact hbij.ncard_eq.symm
      rw [hun, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hA_eq, hB_eq]
    dsimp only [S, S'] at hcard_split
    omega

private noncomputable def dirBucket (p : ℝ × ℝ) : Fin 4 :=
  if p.1 ≥ 0 ∧ p.2 ≤ p.1 then 0
  else if p.1 > 0 ∧ p.1 < p.2 then 1
  else if p.1 ≤ 0 ∧ -p.1 ≤ p.2 then 2
  else 3

private lemma dirBucket_prop (p : ℝ × ℝ) (hp2 : 0 ≤ p.2) :
    (dirBucket p = 0 → 0 ≤ p.1 ∧ p.2 ≤ p.1) ∧
    (dirBucket p = 1 → 0 < p.1 ∧ p.1 < p.2) ∧
    (dirBucket p = 2 → p.1 ≤ 0 ∧ -p.1 ≤ p.2) ∧
    (dirBucket p = 3 → p.2 ≤ -p.1 ∧ 0 ≤ p.2) := by
  dsimp [dirBucket]
  by_cases h0 : p.1 ≥ 0 ∧ p.2 ≤ p.1
  · rw [if_pos h0]
    exact ⟨fun _ => h0, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · rw [if_neg h0]
    by_cases h1 : p.1 > 0 ∧ p.1 < p.2
    · rw [if_pos h1]
      exact ⟨fun h => absurd h (by decide), fun _ => h1, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · rw [if_neg h1]
      by_cases h2 : p.1 ≤ 0 ∧ -p.1 ≤ p.2
      · rw [if_pos h2]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h2, fun h => absurd h (by decide)⟩
      · rw [if_neg h2]
        refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨?_, hp2⟩⟩
        by_cases hle : p.1 ≤ 0
        · by_contra hlt; exact h2 ⟨hle, by linarith⟩
        · exfalso
          by_cases hle2 : p.2 ≤ p.1
          · exact h0 ⟨by linarith, hle2⟩
          · exact h1 ⟨by linarith, by linarith⟩

private lemma same_bucket_dist (p q : ℝ × ℝ)
    (hp : p.1 ^ 2 + p.2 ^ 2 = 1 ∧ 0 ≤ p.2) (hq : q.1 ^ 2 + q.2 ^ 2 = 1 ∧ 0 ≤ q.2)
    (heq : dirBucket p = dirBucket q) :
    (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 < 16 / 25 := by
  have hcase : ∀ x₁ y₁ x₂ y₂ : ℝ, 0 ≤ y₁ → y₁ ≤ x₁ → 0 ≤ y₂ → y₂ ≤ x₂ →
      x₁ ^ 2 + y₁ ^ 2 = 1 → x₂ ^ 2 + y₂ ^ 2 = 1 →
      0 ≤ x₁ * x₂ + y₁ * y₂ ∧ 1 ≤ 2 * (x₁ * x₂ + y₁ * y₂) ^ 2 := by
    intro x₁ y₁ x₂ y₂ hy₁ hxy₁ hy₂ hxy₂ hs1 hs2
    have hlag' : (x₁ * x₂ + y₁ * y₂) ^ 2 + (x₁ * y₂ - y₁ * x₂) ^ 2 = 1 := by nlinarith
    have hcross : (x₁ * y₂ - y₁ * x₂) ^ 2 ≤ (x₁ * x₂ + y₁ * y₂) ^ 2 := by
      have h1 : x₁ * y₂ ≤ x₁ * x₂ := mul_le_mul_of_nonneg_left hxy₂ (by linarith)
      have h2 : y₁ * x₂ ≤ x₁ * x₂ := mul_le_mul_of_nonneg_right hxy₁ (by linarith)
      have h3 : 0 ≤ x₁ * y₂ := mul_nonneg (by linarith) hy₂
      have h4 : 0 ≤ y₁ * x₂ := mul_nonneg hy₁ (by linarith)
      have h5 : 0 ≤ y₁ * y₂ := mul_nonneg hy₁ hy₂
      nlinarith
    exact ⟨by nlinarith, by linarith⟩
  have hdot_ge : 0 ≤ p.1 * q.1 + p.2 * q.2 ∧ 1 ≤ 2 * (p.1 * q.1 + p.2 * q.2) ^ 2 := by
    have hpp := dirBucket_prop p hp.2
    have hqp := dirBucket_prop q hq.2
    have hlt := (dirBucket p).2
    rcases (show (dirBucket p).1 = 0 ∨ (dirBucket p).1 = 1 ∨ (dirBucket p).1 = 2 ∨ (dirBucket p).1 = 3 by omega)
      with h | h | h | h
    · have hb : dirBucket p = 0 := Fin.ext h
      have hi0 := hpp.1 hb; have hj0 := hqp.1 (heq.symm.trans hb)
      exact hcase _ _ _ _ hp.2 hi0.2 hq.2 hj0.2 hp.1 hq.1
    · have hb : dirBucket p = 1 := Fin.ext h
      have hi1 := hpp.2.1 hb; have hj1 := hqp.2.1 (heq.symm.trans hb)
      have := hcase p.2 p.1 q.2 q.1 hi1.1.le hi1.2.le hj1.1.le hj1.2.le
        (by linarith [hp.1]) (by linarith [hq.1])
      exact ⟨by linarith, by nlinarith⟩
    · have hb : dirBucket p = 2 := Fin.ext h
      have hi2 := hpp.2.2.1 hb; have hj2 := hqp.2.2.1 (heq.symm.trans hb)
      have := hcase p.2 (-p.1) q.2 (-q.1) (by linarith [hi2.1]) hi2.2
        (by linarith [hj2.1]) hj2.2 (by linarith [hp.1]) (by linarith [hq.1])
      exact ⟨by linarith, by nlinarith⟩
    · have hb : dirBucket p = 3 := Fin.ext h
      have hi3 := hpp.2.2.2 hb; have hj3 := hqp.2.2.2 (heq.symm.trans hb)
      have := hcase (-p.1) p.2 (-q.1) q.2 hi3.2 hi3.1 hj3.2 hj3.1
        (by linarith [hp.1]) (by linarith [hq.1])
      exact ⟨by linarith, by nlinarith⟩
  have hnorm : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 2 - 2 * (p.1 * q.1 + p.2 * q.2) := by
    nlinarith [hp.1, hq.1]
  rw [hnorm]
  by_contra hge
  push_neg at hge
  nlinarith [hdot_ge.1, hdot_ge.2]

private lemma same_bucket_cnt (bucket : Fin 21 → Fin 4) :
    45 ≤ (Finset.univ.filter (fun ij : Fin 21 × Fin 21 =>
      ij.1.1 < ij.2.1 ∧ bucket ij.1 = bucket ij.2)).card := by
  let c : Fin 4 → ℕ := fun r => (Finset.univ.filter (fun i : Fin 21 => bucket i = r)).card
  have hsum : ∑ r : Fin 4, c r = 21 := by
    have := Finset.card_eq_sum_card_fiberwise (f := bucket) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [c] using this.symm
  have hpair_sum : 2 * (Finset.univ.filter (fun ij : Fin 21 × Fin 21 =>
      ij.1.1 < ij.2.1 ∧ bucket ij.1 = bucket ij.2)).card =
      ∑ r : Fin 4, c r * (c r - 1) := by
    have hne_eq : (Finset.univ.filter (fun ij : Fin 21 × Fin 21 =>
        ij.1 ≠ ij.2 ∧ bucket ij.1 = bucket ij.2)).card =
        2 * (Finset.univ.filter (fun ij : Fin 21 × Fin 21 =>
          ij.1.1 < ij.2.1 ∧ bucket ij.1 = bucket ij.2)).card := by
      let A := Finset.univ.filter (fun ij : Fin 21 × Fin 21 => ij.1.1 < ij.2.1 ∧ bucket ij.1 = bucket ij.2)
      let B := Finset.univ.filter (fun ij : Fin 21 × Fin 21 => ij.2.1 < ij.1.1 ∧ bucket ij.1 = bucket ij.2)
      have hun : Finset.univ.filter (fun ij : Fin 21 × Fin 21 => ij.1 ≠ ij.2 ∧ bucket ij.1 = bucket ij.2) = A ∪ B := by
        ext ⟨i, j⟩; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, hb⟩
          have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
          rcases lt_or_gt_of_ne hne' with h | h
          · exact Or.inl ⟨h, hb⟩
          · exact Or.inr ⟨h, hb⟩
        · rintro (⟨h, hb⟩ | ⟨h, hb⟩)
          · exact ⟨fun heq => by rw [heq] at h; exact lt_irrefl _ h, hb⟩
          · exact ⟨fun heq => by rw [heq] at h; exact lt_irrefl _ h, hb⟩
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
        simp only [A, B, Finset.mem_filter] at h1 h2; omega
      have hAB : B.card = A.card := by
        apply Finset.card_bij (fun ij _ => (ij.2, ij.1))
        · intro ⟨i, j⟩ h; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact ⟨h.1, h.2.symm⟩
        · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
        · intro ⟨i, j⟩ h; refine ⟨(j, i), ?_, rfl⟩
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact ⟨h.1, h.2.symm⟩
      rw [hun, Finset.card_union_of_disjoint hdisj, hAB]; ring
    rw [← hne_eq]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun ij : Fin 21 × Fin 21 => bucket ij.1)
      (s := Finset.univ.filter (fun ij : Fin 21 × Fin 21 => ij.1 ≠ ij.2 ∧ bucket ij.1 = bucket ij.2))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl fun r _ => ?_
    let Sr := Finset.univ.filter (fun i : Fin 21 => bucket i = r)
    have heq_r : (Finset.univ.filter (fun ij : Fin 21 × Fin 21 => ij.1 ≠ ij.2 ∧ bucket ij.1 = bucket ij.2)).filter
        (fun ij => bucket ij.1 = r) = Sr.offDiag := by
      ext ⟨i, j⟩; simp only [Sr, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hne, hb⟩, hr⟩; exact ⟨hr, hb.symm.trans hr, hne⟩
      · rintro ⟨hr1, hr2, hne⟩; exact ⟨⟨hne, hr1.trans hr2.symm⟩, hr1⟩
    rw [heq_r, Finset.offDiag_card]
    dsimp [c, Sr]
    cases Sr.card with
    | zero => simp
    | succ k => simp [Nat.mul_succ]
  have h4 : c 0 + c 1 + c 2 + c 3 = 21 := by
    rw [Fin.sum_univ_four] at hsum; exact hsum
  have hcast : ∀ k : ℕ, ((k * (k - 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    intro k; cases k with
    | zero => simp
    | succ m => push_cast; ring
  have hsq : 90 ≤ ∑ r : Fin 4, c r * (c r - 1) := by
    rw [Fin.sum_univ_four]
    have h4Z : (c 0 : ℤ) + c 1 + c 2 + c 3 = 21 := by exact_mod_cast h4
    have hsqZ : (90 : ℤ) ≤
        ((c 0 * (c 0 - 1) + c 1 * (c 1 - 1) + c 2 * (c 2 - 1) + c 3 * (c 3 - 1) : ℕ) : ℤ) := by
      simp only [Nat.cast_add, hcast]
      nlinarith [sq_nonneg ((c 0 : ℤ) - c 1), sq_nonneg ((c 0 : ℤ) - c 2),
        sq_nonneg ((c 0 : ℤ) - c 3), sq_nonneg ((c 1 : ℤ) - c 2),
        sq_nonneg ((c 1 : ℤ) - c 3), sq_nonneg ((c 2 : ℤ) - c 3)]
    exact_mod_cast hsqZ
  omega

private lemma crossPairs_card_840 :
    (Finset.univ.filter (fun pq : Fin 42 × Fin 42 =>
      pq.1.1 < pq.2.1 ∧ pq.1.1 / 2 < pq.2.1 / 2)).card = 840 := by
  have hcard_eq : (Finset.univ.filter (fun pq : Fin 42 × Fin 42 =>
      pq.1.1 < pq.2.1 ∧ pq.1.1 / 2 < pq.2.1 / 2)).card =
      ∑ p : Fin 42, (Finset.univ.filter (fun q : Fin 42 => p.1 < q.1 ∧ p.1 / 2 < q.1 / 2)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.card_filter]
  rw [hcard_eq]
  have hinner : ∀ p : Fin 42,
      (Finset.univ.filter (fun q : Fin 42 => p.1 < q.1 ∧ p.1 / 2 < q.1 / 2)).card =
        42 - 2 * (p.1 / 2 + 1) := by
    intro p
    let m := 42 - 2 * (p.1 / 2 + 1)
    let f : Fin m → Fin 42 := fun k => ⟨2 * (p.1 / 2 + 1) + k.1, by have := k.2; omega⟩
    have hfilt : Finset.univ.filter (fun q : Fin 42 => p.1 < q.1 ∧ p.1 / 2 < q.1 / 2) =
        Finset.univ.image f := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨_, hdiv⟩
        refine ⟨⟨q.1 - 2 * (p.1 / 2 + 1), by have := q.2; omega⟩, ?_⟩
        apply Fin.ext; dsimp [f]; omega
      · rintro ⟨k, rfl⟩
        have := k.2; dsimp [f]; omega
    rw [hfilt, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [f] at this; omega)), Finset.card_fin]
  simp_rw [hinner]
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range (2 * n), (2 * n - 2 * (k / 2 + 1)) = 2 * n * (n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : 2 * n + 2 - 2 * (2 * n / 2 + 1) = 0 := by omega
      have h2 : 2 * n + 2 - 2 * ((2 * n + 1) / 2 + 1) = 0 := by omega
      rw [h1, h2, add_zero, add_zero]
      have hstep : ∑ k ∈ Finset.range (2 * n), (2 * n + 2 - 2 * (k / 2 + 1)) =
          ∑ k ∈ Finset.range (2 * n), ((2 * n - 2 * (k / 2 + 1)) + 2) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        omega
      rw [hstep, Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_range, smul_eq_mul]
      cases n <;> simp <;> ring
  rw [Fin.sum_univ_eq_sum_range (fun k => 42 - 2 * (k / 2 + 1)) 42]
  exact hsum 21

private noncomputable def stripLines21 (u : Fin 21 → ℝ × ℝ) (a : Fin 21 → ℝ) : Fin 42 → ℝ × ℝ × ℝ := fun k =>
  let i : Fin 21 := ⟨k.1 / 2, by omega⟩
  if k.1 % 2 = 0 then ((u i).1, (u i).2, a i) else ((u i).1, (u i).2, a i + 4 / 5)

private lemma stripLines21_isUnitChord (u : Fin 21 → ℝ × ℝ) (a : Fin 21 → ℝ)
    (hv : myValidPairs (4 / 5) u a) (k : Fin 42) : isUnitChord (stripLines21 u a k) := by
  have hi := hv.1 ⟨k.1 / 2, by omega⟩
  dsimp [stripLines21]
  split_ifs
  · exact ⟨hi.1, abs_lt.mpr ⟨hi.2.1, by linarith⟩⟩
  · exact ⟨hi.1, abs_lt.mpr ⟨by linarith, hi.2.2⟩⟩

private lemma regionCount_le_diskSignSet21 (u : Fin 21 → ℝ × ℝ) (a : Fin 21 → ℝ) :
    myRegionCount (4 / 5) u a ≤ (diskSignSet (stripLines21 u a)).ncard := by
  classical
  let toSign : (Fin 21 → Fin 3) → (Fin 42 → Bool) := fun s k =>
    if k.1 % 2 = 0 then decide (s ⟨k.1 / 2, by omega⟩ ≠ 0)
    else decide (s ⟨k.1 / 2, by omega⟩ = 2)
  have hinj : Function.Injective toSign := by
    intro s₁ s₂ h
    funext i
    have h0 := congrFun h ⟨2 * i.1, by omega⟩
    have h1 := congrFun h ⟨2 * i.1 + 1, by omega⟩
    simp only [toSign, Nat.mul_mod_right, ite_true, show (2 * i.1) / 2 = i.1 by omega,
      show (2 * i.1 + 1) % 2 ≠ 0 by omega, ite_false, show (2 * i.1 + 1) / 2 = i.1 by omega] at h0 h1
    have h0' : ((s₁ i).1 = 0) ↔ ((s₂ i).1 = 0) := by
      have h0'' : s₁ i = 0 ↔ s₂ i = 0 := by simpa using h0
      simpa only [Fin.ext_iff, Fin.val_zero] using h0''
    have h1' : ((s₁ i).1 = 2) ↔ ((s₂ i).1 = 2) := by
      have h1'' : s₁ i = 2 ↔ s₂ i = 2 := by simpa using h1
      simpa only [Fin.ext_iff, Fin.val_two] using h1''
    have ha := (s₁ i).2; have hb := (s₂ i).2
    apply Fin.ext
    omega
  have himg : Set.MapsTo toSign
      {s : Fin 21 → Fin 3 | (∃ i, s i = 1) ∧
        ∃ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 < 1 ∧
          ∀ i, (s i = 0 ∧ myProj (u i) x < a i) ∨
            (s i = 1 ∧ a i < myProj (u i) x ∧ myProj (u i) x < a i + 4 / 5) ∨
            (s i = 2 ∧ a i + 4 / 5 < myProj (u i) x)} (diskSignSet (stripLines21 u a)) := by
    rintro s ⟨_, x, hx, hs⟩
    refine ⟨x, hx, fun k => ?_⟩
    have hsk := hs ⟨k.1 / 2, by omega⟩
    dsimp [toSign, stripLines21, evalLine, myProj] at hsk ⊢
    by_cases hmod : k.1 % 2 = 0
    · simp only [hmod, ↓reduceIte]
      rcases hsk with ⟨hs0, hlt⟩ | ⟨hs1, hgt, hlt⟩ | ⟨hs2, hgt⟩
      · simp [hs0]; linarith
      · simp [hs1]; linarith
      · simp [hs2]; linarith
    · simp only [hmod, ↓reduceIte]
      rcases hsk with ⟨hs0, hlt⟩ | ⟨hs1, hgt, hlt⟩ | ⟨hs2, hgt⟩
      · simp [hs0]; linarith
      · simp [hs1]; linarith
      · simp [hs2]; linarith
  unfold myRegionCount
  rw [← Set.ncard_image_of_injective _ hinj]
  exact Set.ncard_le_ncard himg.image_subset (Set.toFinite _)

private lemma not_all_four_same_bucket (u : Fin 21 → ℝ × ℝ) (a : Fin 21 → ℝ)
    (hv : myValidPairs (4 / 5) u a) (i j : Fin 21)
    (hbuk : dirBucket (if (u i).2 > 0 ∨ ((u i).2 = 0 ∧ (u i).1 ≥ 0) then u i else (-(u i).1, -(u i).2)) =
            dirBucket (if (u j).2 > 0 ∨ ((u j).2 = 0 ∧ (u j).1 ≥ 0) then u j else (-(u j).1, -(u j).2))) :
    ¬ (interInDisk (stripLines21 u a) ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩ ∧
       interInDisk (stripLines21 u a) ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ ∧
       interInDisk (stripLines21 u a) ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1, by omega⟩ ∧
       interInDisk (stripLines21 u a) ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩) := by
  let L := stripLines21 u a
  let v : Fin 21 → ℝ × ℝ := fun r =>
    if (u r).2 > 0 ∨ ((u r).2 = 0 ∧ (u r).1 ≥ 0) then u r else (-(u r).1, -(u r).2)
  let b : Fin 21 → ℝ := fun r =>
    if (u r).2 > 0 ∨ ((u r).2 = 0 ∧ (u r).1 ≥ 0) then a r else -(a r + 4 / 5)
  have hv_unit : ∀ r, (v r).1 ^ 2 + (v r).2 ^ 2 = 1 ∧ 0 ≤ (v r).2 := by
    intro r
    have hu := (hv.1 r).1
    dsimp [v]
    split_ifs with h
    · exact ⟨hu, by rcases h with h1 | ⟨h2, _⟩ <;> linarith⟩
    · push_neg at h
      exact ⟨by linarith [hu], by linarith [h.1]⟩
  rintro ⟨h00, h01, h10, h11⟩
  have hdist : ((v i).1 - (v j).1) ^ 2 + ((v i).2 - (v j).2) ^ 2 < 16 / 25 :=
    same_bucket_dist (v i) (v j) (hv_unit i) (hv_unit j) hbuk
  have hex_pq : (∃ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 < 1 ∧
        myProj (v i) p = b i + 4 / 5 ∧ myProj (v j) p = b j) ∧
      (∃ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 < 1 ∧
        myProj (v i) q = b i ∧ myProj (v j) q = b j + 4 / 5) := by
    have hL_eq : ∀ (r : Fin 21) (x : ℝ × ℝ),
        (evalLine (L ⟨2 * r.1, by omega⟩) x = 0 ↔
          if (u r).2 > 0 ∨ ((u r).2 = 0 ∧ (u r).1 ≥ 0) then myProj (v r) x = b r
          else myProj (v r) x = b r + 4 / 5) ∧
        (evalLine (L ⟨2 * r.1 + 1, by omega⟩) x = 0 ↔
          if (u r).2 > 0 ∨ ((u r).2 = 0 ∧ (u r).1 ≥ 0) then myProj (v r) x = b r + 4 / 5
          else myProj (v r) x = b r) := by
      intro r x
      have hmod0 : (2 * r.1) % 2 = 0 := Nat.mul_mod_right 2 r.1
      have hdiv0 : (2 * r.1) / 2 = r.1 := by omega
      have hmod1 : (2 * r.1 + 1) % 2 ≠ 0 := by omega
      have hdiv1 : (2 * r.1 + 1) / 2 = r.1 := by omega
      by_cases hr : (u r).2 > 0 ∨ ((u r).2 = 0 ∧ (u r).1 ≥ 0)
      · constructor
        · dsimp only [L, stripLines21, evalLine, myProj, v, b]
          simp only [hmod0, hdiv0, hr, ↓reduceIte, Fin.eta]
          constructor <;> intro h <;> linarith
        · dsimp only [L, stripLines21, evalLine, myProj, v, b]
          simp only [hmod1, hdiv1, hr, ↓reduceIte, Fin.eta]
          constructor <;> intro h <;> linarith
      · constructor
        · dsimp only [L, stripLines21, evalLine, myProj, v, b]
          simp only [hmod0, hdiv0, hr, ↓reduceIte, Fin.eta]
          constructor <;> intro h <;> linarith
        · dsimp only [L, stripLines21, evalLine, myProj, v, b]
          simp only [hmod1, hdiv1, hr, ↓reduceIte, Fin.eta]
          constructor <;> intro h <;> linarith
    by_cases hi : (u i).2 > 0 ∨ ((u i).2 = 0 ∧ (u i).1 ≥ 0) <;>
      by_cases hj : (u j).2 > 0 ∨ ((u j).2 = 0 ∧ (u j).1 ≥ 0)
    · rcases h10 with ⟨p, hp, h1, h2⟩; rcases h01 with ⟨q, hq, h3, h4⟩
      exact ⟨⟨p, hp, by simpa [hi] using (hL_eq i p).2.mp h1, by simpa [hj] using (hL_eq j p).1.mp h2⟩,
        ⟨q, hq, by simpa [hi] using (hL_eq i q).1.mp h3, by simpa [hj] using (hL_eq j q).2.mp h4⟩⟩
    · rcases h11 with ⟨p, hp, h1, h2⟩; rcases h00 with ⟨q, hq, h3, h4⟩
      exact ⟨⟨p, hp, by simpa [hi] using (hL_eq i p).2.mp h1, by simpa [hj] using (hL_eq j p).2.mp h2⟩,
        ⟨q, hq, by simpa [hi] using (hL_eq i q).1.mp h3, by simpa [hj] using (hL_eq j q).1.mp h4⟩⟩
    · rcases h00 with ⟨p, hp, h1, h2⟩; rcases h11 with ⟨q, hq, h3, h4⟩
      exact ⟨⟨p, hp, by simpa [hi] using (hL_eq i p).1.mp h1, by simpa [hj] using (hL_eq j p).1.mp h2⟩,
        ⟨q, hq, by simpa [hi] using (hL_eq i q).2.mp h3, by simpa [hj] using (hL_eq j q).2.mp h4⟩⟩
    · rcases h01 with ⟨p, hp, h1, h2⟩; rcases h10 with ⟨q, hq, h3, h4⟩
      exact ⟨⟨p, hp, by simpa [hi] using (hL_eq i p).1.mp h1, by simpa [hj] using (hL_eq j p).2.mp h2⟩,
        ⟨q, hq, by simpa [hi] using (hL_eq i q).2.mp h3, by simpa [hj] using (hL_eq j q).1.mp h4⟩⟩
  rcases hex_pq with ⟨⟨p, hp, hpi, hpj⟩, ⟨q, hq, hqi, hqj⟩⟩
  have hdot : ((v i).1 - (v j).1) * (p.1 - q.1) + ((v i).2 - (v j).2) * (p.2 - q.2) = 8 / 5 := by
    dsimp [myProj] at hpi hpj hqi hqj; linarith
  have hcs : (((v i).1 - (v j).1) * (p.1 - q.1) + ((v i).2 - (v j).2) * (p.2 - q.2)) ^ 2 ≤
      (((v i).1 - (v j).1) ^ 2 + ((v i).2 - (v j).2) ^ 2) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
    nlinarith [sq_nonneg (((v i).1 - (v j).1) * (p.2 - q.2) - ((v i).2 - (v j).2) * (p.1 - q.1))]
  have hpq : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 < 4 := by
    nlinarith [sq_nonneg (p.1 + q.1), sq_nonneg (p.2 + q.2)]
  rw [hdot] at hcs
  nlinarith [sq_nonneg ((v i).1 - (v j).1), sq_nonneg ((v i).2 - (v j).2),
    sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]

private lemma upper_bound_21 (u : Fin 21 → ℝ × ℝ) (a : Fin 21 → ℝ)
    (hv : myValidPairs (4 / 5) u a) : myRegionCount (4 / 5) u a ≤ 838 := by
  classical
  let L := stripLines21 u a
  have hL : ∀ k : Fin 42, isUnitChord (L k) := stripLines21_isUnitChord u a hv
  have hreg_le : myRegionCount (4 / 5) u a ≤ (diskSignSet L).ncard :=
    regionCount_le_diskSignSet21 u a
  have hmain := ncard_diskSignSet_le 42 L hL
  let bucket : Fin 21 → Fin 4 := fun r =>
    dirBucket (if (u r).2 > 0 ∨ ((u r).2 = 0 ∧ (u r).1 ≥ 0) then u r else (-(u r).1, -(u r).2))
  have hnot_all_four : ∀ i j : Fin 21, i.1 < j.1 → bucket i = bucket j →
      ¬ (interInDisk L ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩ ∧
         interInDisk L ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ ∧
         interInDisk L ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1, by omega⟩ ∧
         interInDisk L ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩) :=
    fun i j _ hbuk => not_all_four_same_bucket u a hv i j hbuk
  have hsame_cnt : 45 ≤ (Finset.univ.filter (fun ij : Fin 21 × Fin 21 =>
      ij.1.1 < ij.2.1 ∧ bucket ij.1 = bucket ij.2)).card := same_bucket_cnt bucket
  have hinter_le : {pq : Fin 42 × Fin 42 | pq.1.1 < pq.2.1 ∧ interInDisk L pq.1 pq.2}.ncard ≤ 795 := by
    let allInter := Finset.univ.filter (fun pq : Fin 42 × Fin 42 => pq.1.1 < pq.2.1 ∧ interInDisk L pq.1 pq.2)
    have hnc : {pq : Fin 42 × Fin 42 | pq.1.1 < pq.2.1 ∧ interInDisk L pq.1 pq.2}.ncard = allInter.card := by
      rw [← Set.ncard_coe_finset allInter]; congr 1; ext pq; simp [allInter]
    rw [hnc]
    let crossPairs := Finset.univ.filter (fun pq : Fin 42 × Fin 42 =>
      pq.1.1 < pq.2.1 ∧ pq.1.1 / 2 < pq.2.1 / 2)
    have hsub : allInter ⊆ crossPairs := by
      intro ⟨p, q⟩ hpq
      simp only [allInter, crossPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
      refine ⟨hpq.1, ?_⟩
      by_contra hge
      have hdiv : p.1 / 2 = q.1 / 2 := by omega
      have hmodp : p.1 % 2 = 0 := by omega
      have hmodq : q.1 % 2 = 1 := by omega
      rcases hpq.2 with ⟨x, _, h1, h2⟩
      simp only [L, stripLines21, hmodp, hmodq, ite_true, show (1 : ℕ) ≠ 0 by omega, ite_false, evalLine] at h1 h2
      have heq : (⟨p.1 / 2, by omega⟩ : Fin 21) = ⟨q.1 / 2, by omega⟩ := Fin.ext hdiv
      rw [heq] at h1
      linarith
    have hcross_card : crossPairs.card = 840 := crossPairs_card_840
    let sameBuck := Finset.univ.filter (fun ij : Fin 21 × Fin 21 =>
      ij.1.1 < ij.2.1 ∧ bucket ij.1 = bucket ij.2)
    have hmissing : ∀ ij ∈ sameBuck, ∃ pq ∈ crossPairs \ allInter,
        pq.1.1 / 2 = ij.1.1 ∧ pq.2.1 / 2 = ij.2.1 := by
      intro ⟨i, j⟩ hij
      simp only [sameBuck, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      have hna := hnot_all_four i j hij.1 hij.2
      by_cases h00 : interInDisk L ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩
      · by_cases h01 : interInDisk L ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩
        · by_cases h10 : interInDisk L ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1, by omega⟩
          · have h11 : ¬ interInDisk L ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ :=
              fun h => hna ⟨h00, h01, h10, h⟩
            refine ⟨(⟨2 * i.1 + 1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩), ?_, by dsimp; omega, by dsimp; omega⟩
            simp only [Finset.mem_sdiff, crossPairs, allInter, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨by omega, by omega⟩, fun h => h11 h.2⟩
          · refine ⟨(⟨2 * i.1 + 1, by omega⟩, ⟨2 * j.1, by omega⟩), ?_, by dsimp; omega, by dsimp; omega⟩
            simp only [Finset.mem_sdiff, crossPairs, allInter, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨by omega, by omega⟩, fun h => h10 h.2⟩
        · refine ⟨(⟨2 * i.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩), ?_, by dsimp; omega, by dsimp; omega⟩
          simp only [Finset.mem_sdiff, crossPairs, allInter, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨by omega, by omega⟩, fun h => h01 h.2⟩
      · refine ⟨(⟨2 * i.1, by omega⟩, ⟨2 * j.1, by omega⟩), ?_, by dsimp; omega, by dsimp; omega⟩
        simp only [Finset.mem_sdiff, crossPairs, allInter, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨by omega, by omega⟩, fun h => h00 h.2⟩
    have hdiff_ge : sameBuck.card ≤ (crossPairs \ allInter).card := by
      let f : Fin 21 × Fin 21 → Fin 42 × Fin 42 := fun ij =>
        if h : ij ∈ sameBuck then (hmissing ij h).choose else (0, 0)
      have hmaps : ∀ ij ∈ sameBuck, f ij ∈ crossPairs \ allInter := fun ij h => by
        dsimp [f]; rw [dif_pos h]; exact (hmissing ij h).choose_spec.1
      have hinj : Set.InjOn f sameBuck := by
        intro ij₁ h1 ij₂ h2 heq
        rw [Finset.mem_coe] at h1 h2
        have hs1 := (hmissing ij₁ h1).choose_spec.2
        have hs2 := (hmissing ij₂ h2).choose_spec.2
        dsimp [f] at heq; rw [dif_pos h1, dif_pos h2] at heq
        rw [heq] at hs1
        exact Prod.ext (Fin.ext (hs1.1.symm.trans hs2.1)) (Fin.ext (hs1.2.symm.trans hs2.2))
      exact Finset.card_le_card_of_injOn f hmaps hinj
    have hcard_sdiff : (crossPairs \ allInter).card = crossPairs.card - allInter.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have hsame_cnt' : 45 ≤ sameBuck.card := hsame_cnt
    omega
  omega

private lemma three_circle_line_impossible {A B C : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    {P₁ P₂ P₃ : ℝ × ℝ}
    (h1 : P₁.1 ^ 2 + P₁.2 ^ 2 = 1) (h2 : P₂.1 ^ 2 + P₂.2 ^ 2 = 1) (h3 : P₃.1 ^ 2 + P₃.2 ^ 2 = 1)
    (hl1 : A * P₁.1 + B * P₁.2 = C) (hl2 : A * P₂.1 + B * P₂.2 = C) (hl3 : A * P₃.1 + B * P₃.2 = C)
    (h12 : P₁ ≠ P₂) (h13 : P₁ ≠ P₃) (h23 : P₂ ≠ P₃) : False := by
  have hdet : (P₂.1 - P₁.1) * (P₃.2 - P₁.2) - (P₂.2 - P₁.2) * (P₃.1 - P₁.1) = 0 := by
    have ha : A * (P₂.1 - P₁.1) + B * (P₂.2 - P₁.2) = 0 := by linarith
    have hb : A * (P₃.1 - P₁.1) + B * (P₃.2 - P₁.2) = 0 := by linarith
    rcases hAB with hA | hB
    · have : A * ((P₂.1 - P₁.1) * (P₃.2 - P₁.2) - (P₂.2 - P₁.2) * (P₃.1 - P₁.1)) = 0 := by
        linear_combination (P₃.2 - P₁.2) * ha - (P₂.2 - P₁.2) * hb
      exact (mul_eq_zero.mp this).resolve_left hA
    · have : B * ((P₂.1 - P₁.1) * (P₃.2 - P₁.2) - (P₂.2 - P₁.2) * (P₃.1 - P₁.1)) = 0 := by
        linear_combination (P₂.1 - P₁.1) * hb - (P₃.1 - P₁.1) * ha
      exact (mul_eq_zero.mp this).resolve_left hB
  have h12_pos : 0 < (P₂.1 - P₁.1) ^ 2 + (P₂.2 - P₁.2) ^ 2 := by
    by_contra hle; push_neg at hle
    have hx : P₂.1 - P₁.1 = 0 := by nlinarith [sq_nonneg (P₂.1 - P₁.1), sq_nonneg (P₂.2 - P₁.2)]
    have hy : P₂.2 - P₁.2 = 0 := by nlinarith [sq_nonneg (P₂.1 - P₁.1), sq_nonneg (P₂.2 - P₁.2)]
    exact h12 (Prod.ext (by linarith) (by linarith))
  let t : ℝ := ((P₃.1 - P₁.1) * (P₂.1 - P₁.1) + (P₃.2 - P₁.2) * (P₂.2 - P₁.2)) /
    ((P₂.1 - P₁.1) ^ 2 + (P₂.2 - P₁.2) ^ 2)
  have ht1 : P₃.1 - P₁.1 = t * (P₂.1 - P₁.1) := by
    dsimp [t]; field_simp [h12_pos.ne']; linear_combination -(P₂.2 - P₁.2) * hdet
  have ht2 : P₃.2 - P₁.2 = t * (P₂.2 - P₁.2) := by
    dsimp [t]; field_simp [h12_pos.ne']; linear_combination (P₂.1 - P₁.1) * hdet
  have hquad : t * (t - 1) * ((P₂.1 - P₁.1) ^ 2 + (P₂.2 - P₁.2) ^ 2) = 0 := by
    have hp3x : P₃.1 = P₁.1 + t * (P₂.1 - P₁.1) := by linarith
    have hp3y : P₃.2 = P₁.2 + t * (P₂.2 - P₁.2) := by linarith
    rw [hp3x, hp3y] at h3
    linear_combination h3 - (1 - t) * h1 - t * h2
  have ht01 : t = 0 ∨ t = 1 := by
    have := (mul_eq_zero.mp hquad).resolve_right h12_pos.ne'
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases ht01 with ht0 | ht1'
  · rw [ht0] at ht1 ht2; simp at ht1 ht2; exact h13 (Prod.ext (by linarith) (by linarith))
  · rw [ht1'] at ht1 ht2; simp at ht1 ht2; exact h23 (Prod.ext (by linarith) (by linarith))

private lemma ncard_diskSignSet_ge :
    ∀ (m : ℕ) (L : Fin m → ℝ × ℝ × ℝ), (∀ k, isUnitChord (L k)) →
      (∀ p q : Fin m, p ≠ q → ∀ x : ℝ × ℝ,
        evalLine (L p) x = 0 → evalLine (L q) x = 0 →
        (L p).2.1 * (L q).1 - (L p).1 * (L q).2.1 ≠ 0) →
      (∀ p q r : Fin m, p ≠ q → p ≠ r → q ≠ r →
        ∀ x : ℝ × ℝ, ¬ (evalLine (L p) x = 0 ∧ evalLine (L q) x = 0 ∧ evalLine (L r) x = 0)) →
      1 + m + {pq : Fin m × Fin m | pq.1.1 < pq.2.1 ∧ interInDisk L pq.1 pq.2}.ncard ≤
        (diskSignSet L).ncard
  | 0, L, _, _, _ => by
    have hne : (diskSignSet L).Nonempty :=
      ⟨fun k => k.elim0, (0, 0), by norm_num, fun k => k.elim0⟩
    have hpos : 0 < (diskSignSet L).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
    have h0 : {pq : Fin 0 × Fin 0 | pq.1.1 < pq.2.1 ∧ interInDisk L pq.1 pq.2} = ∅ := by
      ext ⟨p, _⟩; exact p.elim0
    rw [h0, Set.ncard_empty]
    omega
  | m + 1, L, hL, hpar_disj, hno3 => by
    classical
    let L' : Fin m → ℝ × ℝ × ℝ := fun k => L k.castSucc
    let l := L (Fin.last m)
    have hl := hL (Fin.last m)
    have hL' : ∀ k, isUnitChord (L' k) := fun k => hL k.castSucc
    have hpar_disj' : ∀ p q : Fin m, p ≠ q → ∀ x : ℝ × ℝ,
        evalLine (L' p) x = 0 → evalLine (L' q) x = 0 →
        (L' p).2.1 * (L' q).1 - (L' p).1 * (L' q).2.1 ≠ 0 :=
      fun p q hpq x => hpar_disj p.castSucc q.castSucc (fun h => hpq (Fin.castSucc_injective m h)) x
    have hno3' : ∀ p q r : Fin m, p ≠ q → p ≠ r → q ≠ r →
        ∀ x : ℝ × ℝ, ¬ (evalLine (L' p) x = 0 ∧ evalLine (L' q) x = 0 ∧ evalLine (L' r) x = 0) :=
      fun p q r hpq hpr hqr x => hno3 p.castSucc q.castSucc r.castSucc
        (fun h => hpq (Fin.castSucc_injective m h))
        (fun h => hpr (Fin.castSucc_injective m h))
        (fun h => hqr (Fin.castSucc_injective m h)) x
    have ih := ncard_diskSignSet_ge m L' hL' hpar_disj' hno3'
    let S := diskSignSet L
    let S' := diskSignSet L'
    let splitSet : Set (Fin m → Bool) := {τ | Fin.snoc τ false ∈ S ∧ Fin.snoc τ true ∈ S}
    have hperturb : ∀ (x : ℝ × ℝ) (τ : Fin m → Bool),
        x.1 ^ 2 + x.2 ^ 2 < 1 → evalLine l x = 0 →
        (∀ k : Fin m, if τ k then 0 < evalLine (L' k) x else evalLine (L' k) x < 0) →
        τ ∈ splitSet := by
      intro x τ hxd hxl hxs
      have hex_both : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
          ∃ ε : ℝ, 0 < ε ∧
            (x.1 + (sgn * ε) * l.1) ^ 2 + (x.2 + (sgn * ε) * l.2.1) ^ 2 < 1 ∧
            ∀ k : Fin m, if τ k then 0 < evalLine (L' k) (x.1 + (sgn * ε) * l.1, x.2 + (sgn * ε) * l.2.1)
              else evalLine (L' k) (x.1 + (sgn * ε) * l.1, x.2 + (sgn * ε) * l.2.1) < 0 := by
        intro sgn _
        have hcont_disk : Continuous (fun ε : ℝ =>
            (x.1 + (sgn * ε) * l.1) ^ 2 + (x.2 + (sgn * ε) * l.2.1) ^ 2) := by fun_prop
        have h1 : ∀ᶠ ε in nhds (0 : ℝ),
            (x.1 + (sgn * ε) * l.1) ^ 2 + (x.2 + (sgn * ε) * l.2.1) ^ 2 < 1 :=
          hcont_disk.continuousAt.eventually (gt_mem_nhds (by simpa using hxd))
        have h2 : ∀ k : Fin m, ∀ᶠ ε in nhds (0 : ℝ),
            if τ k then 0 < evalLine (L' k) (x.1 + (sgn * ε) * l.1, x.2 + (sgn * ε) * l.2.1)
            else evalLine (L' k) (x.1 + (sgn * ε) * l.1, x.2 + (sgn * ε) * l.2.1) < 0 := by
          intro k
          have hc : Continuous (fun ε : ℝ =>
              evalLine (L' k) (x.1 + (sgn * ε) * l.1, x.2 + (sgn * ε) * l.2.1)) := by
            unfold evalLine; fun_prop
          have hk := hxs k
          cases htk : τ k <;> simp [htk] at hk ⊢
          · exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hk))
          · exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hk))
        obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and (Filter.eventually_all.mpr h2))
        refine ⟨r / 2, by linarith, ?_⟩
        exact hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
      obtain ⟨εm, hεm, hdm, hsm⟩ := hex_both (-1) (Or.inr rfl)
      obtain ⟨εp, hεp, hdp, hsp⟩ := hex_both 1 (Or.inl rfl)
      constructor
      · refine ⟨(x.1 + (-1 * εm) * l.1, x.2 + (-1 * εm) * l.2.1), hdm, fun k => ?_⟩
        refine Fin.lastCases ?_ (fun j => by simpa [Fin.snoc_castSucc] using hsm j) k
        simp only [Fin.snoc_last, Bool.false_eq_true, ite_false]
        have : evalLine l (x.1 + (-1 * εm) * l.1, x.2 + (-1 * εm) * l.2.1) =
            evalLine l x - εm * (l.1 ^ 2 + l.2.1 ^ 2) := by simp only [evalLine]; ring
        rw [this, hxl, hl.1]; linarith
      · refine ⟨(x.1 + (1 * εp) * l.1, x.2 + (1 * εp) * l.2.1), hdp, fun k => ?_⟩
        refine Fin.lastCases ?_ (fun j => by simpa [Fin.snoc_castSucc] using hsp j) k
        simp only [Fin.snoc_last, ite_true]
        have : evalLine l (x.1 + (1 * εp) * l.1, x.2 + (1 * εp) * l.2.1) =
            evalLine l x + εp * (l.1 ^ 2 + l.2.1 ^ 2) := by simp only [evalLine]; ring
        rw [this, hxl, hl.1]; linarith
    have hcard_ge : S'.ncard + splitSet.ncard ≤ S.ncard := by
      let S_f : Set (Fin m → Bool) := {τ | Fin.snoc τ false ∈ S}
      let S_t : Set (Fin m → Bool) := {τ | Fin.snoc τ true ∈ S}
      have hun_eq : S_f ∪ S_t = S' := by
        ext τ
        simp only [S_f, S_t, S, S', diskSignSet, Set.mem_union, Set.mem_setOf_eq]
        constructor
        · rintro (⟨x, hx, hsig⟩ | ⟨x, hx, hsig⟩) <;>
            exact ⟨x, hx, fun k => by simpa [Fin.snoc_castSucc] using hsig k.castSucc⟩
        · rintro ⟨x, hx, hsig⟩
          by_cases hv : evalLine l x = 0
          · exact Or.inr (hperturb x τ hx hv hsig).2
          · rcases lt_or_gt_of_ne hv with hneg | hpos
            · left; refine ⟨x, hx, fun k => Fin.lastCases (by simpa using hneg)
                (fun j => by simpa [Fin.snoc_castSucc] using hsig j) k⟩
            · right; refine ⟨x, hx, fun k => Fin.lastCases (by simpa using hpos)
                (fun j => by simpa [Fin.snoc_castSucc] using hsig j) k⟩
      have hpart : S.ncard = S_f.ncard + S_t.ncard := by
        let Sf' : Set (Fin (m + 1) → Bool) := {σ ∈ S | σ (Fin.last m) = false}
        let St' : Set (Fin (m + 1) → Bool) := {σ ∈ S | σ (Fin.last m) = true}
        have hun : S = Sf' ∪ St' := by
          ext σ; simp only [Sf', St', Set.mem_union, Set.mem_setOf_eq]
          cases h : σ (Fin.last m) <;> simp [h]
        have hdisj : Disjoint Sf' St' := Set.disjoint_left.mpr fun σ h1 h2 => by
          have := h1.2.symm.trans h2.2; simp at this
        have heqf : Sf'.ncard = S_f.ncard := by
          have hbij : Set.BijOn (fun τ => Fin.snoc τ false) S_f Sf' := by
            refine ⟨fun τ hτ => ⟨hτ, by simp⟩,
              fun τ₁ _ τ₂ _ h => by ext k; simpa [Fin.snoc_castSucc] using congrFun h k.castSucc,
              fun σ ⟨hσ, hlast⟩ => ⟨fun k => σ k.castSucc, ?_, ?_⟩⟩
            · have heq : Fin.snoc (fun k => σ k.castSucc) false = σ := by
                ext k; refine Fin.lastCases ?_ (fun j => by simp) k; simp [hlast]
              simpa [S_f, heq] using hσ
            · ext k; refine Fin.lastCases ?_ (fun j => by simp) k; simp [hlast]
          exact (hbij.ncard_eq).symm
        have heqt : St'.ncard = S_t.ncard := by
          have hbij : Set.BijOn (fun τ => Fin.snoc τ true) S_t St' := by
            refine ⟨fun τ hτ => ⟨hτ, by simp⟩,
              fun τ₁ _ τ₂ _ h => by ext k; simpa [Fin.snoc_castSucc] using congrFun h k.castSucc,
              fun σ ⟨hσ, hlast⟩ => ⟨fun k => σ k.castSucc, ?_, ?_⟩⟩
            · have heq : Fin.snoc (fun k => σ k.castSucc) true = σ := by
                ext k; refine Fin.lastCases ?_ (fun j => by simp) k; simp [hlast]
              simpa [S_t, heq] using hσ
            · ext k; refine Fin.lastCases ?_ (fun j => by simp) k; simp [hlast]
          exact (hbij.ncard_eq).symm
        rw [hun, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), heqf, heqt]
      have hinc : (S_f ∪ S_t).ncard + (S_f ∩ S_t).ncard = S_f.ncard + S_t.ncard :=
        Set.ncard_union_add_ncard_inter S_f S_t (Set.toFinite _) (Set.toFinite _)
      rw [hun_eq] at hinc
      have hinter_eq : S_f ∩ S_t = splitSet := rfl
      rw [hinter_eq] at hinc
      omega
    have hsplit_ge : 1 + {k : Fin m | interInDisk L k.castSucc (Fin.last m)}.ncard ≤ splitSet.ncard := by
      let K : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => interInDisk L k.castSucc (Fin.last m))
      have hK_card : K.card = {k : Fin m | interInDisk L k.castSucc (Fin.last m)}.ncard := by
        rw [← Set.ncard_coe_finset K]; congr 1; ext k; simp [K]
      rw [← hK_card]
      let Rbound : ℝ := Real.sqrt (1 - l.2.2 ^ 2)
      have hR_pos : 0 < Rbound := Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hl.2])
      have hR_sq : Rbound ^ 2 = 1 - l.2.2 ^ 2 := Real.sq_sqrt (by nlinarith [abs_lt.mp hl.2])
      have h_param_disk : ∀ t : ℝ, -Rbound < t → t < Rbound →
          (paramLine l t).1 ^ 2 + (paramLine l t).2 ^ 2 < 1 := by
        intro t ht1 ht2
        rw [paramLine_norm_sq hl.1]
        have : t ^ 2 < Rbound ^ 2 := by nlinarith
        linarith
      have hex_root : ∀ k ∈ K, ∃ t : ℝ, -Rbound < t ∧ t < Rbound ∧
          evalLine (L' k) (paramLine l t) = 0 := by
        intro k hk
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rcases hk with ⟨x, hxd, hxk, hxl⟩
        obtain ⟨t, ht⟩ := exists_param_of_eval_zero hl.1 hxl
        have htsq : t ^ 2 < Rbound ^ 2 := by
          have := paramLine_norm_sq hl.1 t; rw [ht] at this; linarith
        exact ⟨t, by nlinarith, by nlinarith, ht.symm ▸ hxk⟩
      let rootT : Fin m → ℝ := fun k => if h : k ∈ K then (hex_root k h).choose else 0
      have hroot_spec : ∀ k (hk : k ∈ K), -Rbound < rootT k ∧ rootT k < Rbound ∧
          evalLine (L' k) (paramLine l (rootT k)) = 0 := by
        intro k hk; dsimp [rootT]; rw [dif_pos hk]; exact (hex_root k hk).choose_spec
      have hroot_inj : Set.InjOn rootT K := by
        intro k₁ h1 k₂ h2 heq
        by_contra hne
        have hs1 := hroot_spec k₁ h1
        have hs2 := hroot_spec k₂ h2
        have hz1 : evalLine (L k₁.castSucc) (paramLine l (rootT k₁)) = 0 := hs1.2.2
        have hz2 : evalLine (L k₂.castSucc) (paramLine l (rootT k₁)) = 0 := heq ▸ hs2.2.2
        have hz3 : evalLine (L (Fin.last m)) (paramLine l (rootT k₁)) = 0 := paramLine_eval hl.1 _
        exact hno3 k₁.castSucc k₂.castSucc (Fin.last m)
          (fun h => hne (Fin.castSucc_injective m h))
          (Fin.castSucc_ne_last k₁) (Fin.castSucc_ne_last k₂) (paramLine l (rootT k₁)) ⟨hz1, hz2, hz3⟩
      let Rset : Finset ℝ := K.image rootT
      have hRset_card : Rset.card = K.card := Finset.card_image_of_injOn hroot_inj
      let Lsort : List ℝ := Rset.sort (· ≤ ·)
      have hLsort_len : Lsort.length = K.card := by rw [Finset.length_sort, hRset_card]
      have hLsort_sorted : Lsort.Pairwise (· < ·) := by
        have h1 := Rset.pairwise_sort (· ≤ ·)
        have h2 := Rset.sort_nodup (· ≤ ·)
        rw [List.pairwise_iff_getElem] at h1 ⊢
        rw [List.nodup_iff_injective_getElem] at h2
        intro i j hi hj hij
        exact lt_of_le_of_ne (h1 i j hi hj hij) (fun heq => by
          have := congrArg Fin.val (h2 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)
          dsimp only at this
          omega)
      have hLsort_mem : ∀ r ∈ Lsort, -Rbound < r ∧ r < Rbound := by
        intro r hr
        rw [Finset.mem_sort, Finset.mem_image] at hr
        obtain ⟨k, hk, rfl⟩ := hr
        exact ⟨(hroot_spec k hk).1, (hroot_spec k hk).2.1⟩
      let extPt : ℕ → ℝ := fun idx =>
        if h0 : idx = 0 then -Rbound
        else if h1 : idx ≤ Lsort.length then Lsort[idx - 1]'(by omega)
        else Rbound
      have hext_mono : ∀ a b : ℕ, a < b → b ≤ K.card + 1 → extPt a < extPt b := by
        intro a b hab hb
        dsimp [extPt]
        by_cases ha0 : a = 0
        · subst ha0
          rw [dif_pos rfl, dif_neg (by omega)]
          split_ifs with hb1
          · exact (hLsort_mem _ (List.getElem_mem (by omega))).1
          · linarith
        · rw [dif_neg ha0, dif_pos (by omega), dif_neg (by omega)]
          split_ifs with hb1
          · rw [List.pairwise_iff_getElem] at hLsort_sorted
            exact hLsort_sorted (a - 1) (b - 1) (by omega) (by omega) (by omega)
          · exact (hLsort_mem _ (List.getElem_mem (by omega))).2
      let sampleT : Fin (K.card + 1) → ℝ := fun i => (extPt i.1 + extPt (i.1 + 1)) / 2
      have hsample_between : ∀ i : Fin (K.card + 1), extPt i.1 < sampleT i ∧ sampleT i < extPt (i.1 + 1) := by
        intro i
        have hlt := hext_mono i.1 (i.1 + 1) (by omega) (by omega)
        dsimp [sampleT]; constructor <;> linarith
      have hsample_bounds : ∀ i : Fin (K.card + 1), -Rbound < sampleT i ∧ sampleT i < Rbound := by
        intro i
        have h1 : extPt 0 ≤ extPt i.1 := by
          by_cases h0 : i.1 = 0
          · rw [h0]
          · exact (hext_mono 0 i.1 (by omega) (by omega)).le
        have h2 : extPt (i.1 + 1) ≤ extPt (K.card + 1) := by
          by_cases hlast : i.1 + 1 = K.card + 1
          · rw [hlast]
          · exact (hext_mono (i.1 + 1) (K.card + 1) (by omega) le_rfl).le
        have he0 : extPt 0 = -Rbound := by simp [extPt]
        have heL : extPt (K.card + 1) = Rbound := by
          simp only [extPt, show ¬ (K.card + 1 = 0) by omega,
            show ¬ (K.card + 1 ≤ Lsort.length) by omega, ↓reduceDIte]
        constructor <;> linarith [(hsample_between i).1, (hsample_between i).2]
      have hsample_not_root : ∀ (i : Fin (K.card + 1)) (k : Fin m),
          evalLine (L' k) (paramLine l (sampleT i)) ≠ 0 := by
        intro i k hz
        have hdisk := h_param_disk (sampleT i) (hsample_bounds i).1 (hsample_bounds i).2
        have hkK : k ∈ K := by
          simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨paramLine l (sampleT i), hdisk, hz, paramLine_eval hl.1 (sampleT i)⟩
        have hα := hpar_disj k.castSucc (Fin.last m) (Fin.castSucc_ne_last k)
          (paramLine l (sampleT i)) hz (paramLine_eval hl.1 _)
        have hrt_eq : sampleT i = rootT k := by
          have h1 := hz; have h2 := (hroot_spec k hkK).2.2
          rw [eval_paramLine_affine] at h1 h2
          exact affine_root_unique h1 h2 hα
        have hmem : sampleT i ∈ Lsort := by
          rw [Finset.mem_sort, hrt_eq]; exact Finset.mem_image_of_mem rootT hkK
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
        have hidx_eq : extPt (idx + 1) = sampleT i := by
          simp only [extPt, show ¬ (idx + 1 = 0) by omega, dif_neg,
            show idx + 1 ≤ Lsort.length by omega, dif_pos, Nat.add_sub_cancel]
          exact hget
        rcases lt_or_ge idx i.1 with hlt | hge
        · have : extPt (idx + 1) ≤ extPt i.1 := by
            by_cases he : idx + 1 = i.1
            · rw [he]
            · exact (hext_mono (idx + 1) i.1 (by omega) (by omega)).le
          linarith [(hsample_between i).1]
        · have : extPt (i.1 + 1) ≤ extPt (idx + 1) := by
            by_cases he : i.1 + 1 = idx + 1
            · rw [he]
            · exact (hext_mono (i.1 + 1) (idx + 1) (by omega) (by omega)).le
          linarith [(hsample_between i).2]
      let sampleSign : Fin (K.card + 1) → (Fin m → Bool) := fun i k =>
        decide (0 < evalLine (L' k) (paramLine l (sampleT i)))
      have hmaps : Set.MapsTo sampleSign Set.univ splitSet := by
        intro i _
        apply hperturb (paramLine l (sampleT i)) (sampleSign i)
          (h_param_disk (sampleT i) (hsample_bounds i).1 (hsample_bounds i).2)
          (paramLine_eval hl.1 (sampleT i))
        intro k
        have hne := hsample_not_root i k
        dsimp [sampleSign]
        by_cases hpos : 0 < evalLine (L' k) (paramLine l (sampleT i))
        · simp [hpos]
        · simp [hpos]; exact lt_of_le_of_ne (not_lt.mp hpos) hne
      have hinj : Function.Injective sampleSign := by
        intro i j hij
        by_contra hne
        wlog hlt : i.1 < j.1 generalizing i j
        · exact @this j i hij.symm (Ne.symm hne) (by omega)
        have hi_lt : i.1 < Lsort.length := by omega
        have hr_mem : Lsort[i.1]'hi_lt ∈ Rset := by
          have hmemL : Lsort[i.1]'hi_lt ∈ Lsort := List.getElem_mem hi_lt
          rwa [Finset.mem_sort] at hmemL
        rw [Finset.mem_image] at hr_mem
        obtain ⟨k, hkK, hrt⟩ := hr_mem
        have hrt_eq : rootT k = extPt (i.1 + 1) := by
          simp only [extPt, show ¬ (i.1 + 1 = 0) by omega,
            show i.1 + 1 ≤ Lsort.length by omega, ↓reduceDIte, Nat.add_sub_cancel]
          exact hrt
        have ht1 : sampleT i < rootT k := by rw [hrt_eq]; exact (hsample_between i).2
        have ht2 : rootT k < sampleT j := by
          have : extPt (i.1 + 1) ≤ extPt j.1 := by
            by_cases he : i.1 + 1 = j.1
            · rw [he]
            · exact (hext_mono (i.1 + 1) j.1 (by omega) (by omega)).le
          linarith [(hsample_between j).1]
        have hz := (hroot_spec k hkK).2.2
        have hα := hpar_disj k.castSucc (Fin.last m) (Fin.castSucc_ne_last k)
          (paramLine l (rootT k)) hz (paramLine_eval hl.1 _)
        have hval_i : evalLine (L' k) (paramLine l (sampleT i)) =
            ((L' k).2.1 * l.1 - (L' k).1 * l.2.1) * (sampleT i - rootT k) := by
          have h1 := eval_paramLine_affine (L' k) l (sampleT i)
          have h2 := eval_paramLine_affine (L' k) l (rootT k)
          rw [hz] at h2; linarith
        have hval_j : evalLine (L' k) (paramLine l (sampleT j)) =
            ((L' k).2.1 * l.1 - (L' k).1 * l.2.1) * (sampleT j - rootT k) := by
          have h1 := eval_paramLine_affine (L' k) l (sampleT j)
          have h2 := eval_paramLine_affine (L' k) l (rootT k)
          rw [hz] at h2; linarith
        have hk_eq := congrFun hij k
        dsimp [sampleSign] at hk_eq
        rw [hval_i, hval_j] at hk_eq
        rcases lt_or_gt_of_ne hα with hαn | hαp
        · have hp1 : 0 < ((L' k).2.1 * l.1 - (L' k).1 * l.2.1) * (sampleT i - rootT k) :=
            mul_pos_of_neg_of_neg hαn (by linarith)
          have hn2 : ¬ (0 < ((L' k).2.1 * l.1 - (L' k).1 * l.2.1) * (sampleT j - rootT k)) :=
            not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hαn.le (by linarith))
          simp [hp1, hn2] at hk_eq
        · have hn1 : ¬ (0 < ((L' k).2.1 * l.1 - (L' k).1 * l.2.1) * (sampleT i - rootT k)) :=
            not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hαp.le (by linarith))
          have hp2 : 0 < ((L' k).2.1 * l.1 - (L' k).1 * l.2.1) * (sampleT j - rootT k) :=
            mul_pos hαp (by linarith)
          simp [hn1, hp2] at hk_eq
      have hcard_le : (Set.univ : Set (Fin (K.card + 1))).ncard ≤ splitSet.ncard := by
        rw [← Set.ncard_image_of_injective _ hinj]
        exact Set.ncard_le_ncard (Set.image_subset_iff.mpr hmaps) (Set.toFinite _)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard_le
      omega
    have hinter_split :
        {pq : Fin (m + 1) × Fin (m + 1) | pq.1.1 < pq.2.1 ∧ interInDisk L pq.1 pq.2}.ncard =
        {pq : Fin m × Fin m | pq.1.1 < pq.2.1 ∧ interInDisk L' pq.1 pq.2}.ncard +
        {k : Fin m | interInDisk L k.castSucc (Fin.last m)}.ncard := by
      let A : Set (Fin (m + 1) × Fin (m + 1)) :=
        {pq | pq.1.1 < pq.2.1 ∧ interInDisk L pq.1 pq.2 ∧ pq.2 ≠ Fin.last m}
      let B : Set (Fin (m + 1) × Fin (m + 1)) :=
        {pq | pq.1.1 < pq.2.1 ∧ interInDisk L pq.1 pq.2 ∧ pq.2 = Fin.last m}
      have hun : {pq : Fin (m + 1) × Fin (m + 1) | pq.1.1 < pq.2.1 ∧ interInDisk L pq.1 pq.2} = A ∪ B := by
        ext pq; simp only [A, B, Set.mem_union, Set.mem_setOf_eq]
        by_cases h : pq.2 = Fin.last m <;> simp [h]
      have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ h1 h2 => h1.2.2 h2.2.2
      have hA_eq : A.ncard = {pq : Fin m × Fin m | pq.1.1 < pq.2.1 ∧ interInDisk L' pq.1 pq.2}.ncard := by
        have hbij : Set.BijOn (fun pq : Fin m × Fin m => (pq.1.castSucc, pq.2.castSucc))
            {pq : Fin m × Fin m | pq.1.1 < pq.2.1 ∧ interInDisk L' pq.1 pq.2} A := by
          refine ⟨fun pq hpq => ⟨hpq.1, hpq.2, Fin.castSucc_ne_last pq.2⟩,
            fun pq₁ _ pq₂ _ h => by
              have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
              exact Prod.ext (Fin.castSucc_injective m h1) (Fin.castSucc_injective m h2),
            by
              rintro ⟨p', q'⟩ hpq
              obtain ⟨q, rfl⟩ := Fin.exists_castSucc_eq.mpr hpq.2.2
              have hp_ne : p' ≠ Fin.last m := fun h => by
                have hlt : p'.1 < q.castSucc.1 := hpq.1
                rw [h] at hlt
                exact absurd hlt (not_lt.mpr (Nat.le_of_lt q.2))
              obtain ⟨p, rfl⟩ := Fin.exists_castSucc_eq.mpr hp_ne
              exact ⟨(p, q), ⟨hpq.1, hpq.2.1⟩, rfl⟩⟩
        exact hbij.ncard_eq.symm
      have hB_eq : B.ncard = {k : Fin m | interInDisk L k.castSucc (Fin.last m)}.ncard := by
        have hbij : Set.BijOn (fun k : Fin m => (k.castSucc, Fin.last m))
            {k : Fin m | interInDisk L k.castSucc (Fin.last m)} B := by
          refine ⟨fun k hk => ⟨k.2, hk, rfl⟩,
            fun k₁ _ k₂ _ h => Fin.castSucc_injective m (congrArg Prod.fst h),
            by
              rintro ⟨p', q'⟩ hpq
              have hq_eq : q' = Fin.last m := hpq.2.2
              subst hq_eq
              have hp_ne : p' ≠ Fin.last m := fun h => by
                have hlt : p'.1 < (Fin.last m).1 := hpq.1
                rw [h] at hlt
                exact lt_irrefl _ hlt
              obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hp_ne
              exact ⟨k, hpq.2.1, rfl⟩⟩
        exact hbij.ncard_eq.symm
      rw [hun, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hA_eq, hB_eq]
    dsimp only [S, S'] at hcard_ge
    omega

private lemma cos_k_pi_div_21_ne_zero (k : Fin 21) :
    Real.cos ((k.1 : ℝ) * Real.pi / 21) ≠ 0 := by
  intro h
  rw [Real.cos_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h1 : ((k.1 : ℝ) / 21) * Real.pi = ((2 * (m : ℝ) + 1) / 2) * Real.pi := by linarith
  have h2 : (k.1 : ℝ) / 21 = (2 * (m : ℝ) + 1) / 2 := mul_right_cancel₀ hpi h1
  have h3 : (2 * k.1 : ℤ) = 21 * (2 * m + 1) := by
    have : (2 * (k.1 : ℝ)) = 21 * (2 * (m : ℝ) + 1) := by linarith
    exact_mod_cast this
  omega

private lemma sin_diff_21_ge {i j : Fin 21} (hij : i.1 < j.1) :
    (2 : ℝ) / 21 ≤ Real.sin (((j.1 : ℝ) - (i.1 : ℝ)) * Real.pi / 21) := by
  set θ := ((j.1 : ℝ) - (i.1 : ℝ)) * Real.pi / 21
  have hpi := Real.pi_pos
  have h1 : Real.pi / 21 ≤ θ := by
    have : (1 : ℝ) ≤ (j.1 : ℝ) - (i.1 : ℝ) := by
      have : i.1 + 1 ≤ j.1 := hij
      exact_mod_cast (show (1 : ℤ) ≤ (j.1 : ℤ) - (i.1 : ℤ) by omega)
    dsimp [θ]; nlinarith
  have h2 : θ ≤ 20 * Real.pi / 21 := by
    have : (j.1 : ℝ) - (i.1 : ℝ) ≤ 20 := by
      have hi := i.2; have hj := j.2
      exact_mod_cast (show (j.1 : ℤ) - (i.1 : ℤ) ≤ 20 by omega)
    dsimp [θ]; nlinarith
  by_cases hhalf : θ ≤ Real.pi / 2
  · calc (2 : ℝ) / 21 = (2 / Real.pi) * (Real.pi / 21) := by field_simp [hpi.ne']
      _ ≤ (2 / Real.pi) * θ := by gcongr
      _ ≤ Real.sin θ := Real.mul_le_sin (by linarith) hhalf
  · push_neg at hhalf
    rw [← Real.sin_pi_sub]
    calc (2 : ℝ) / 21 = (2 / Real.pi) * (Real.pi / 21) := by field_simp [hpi.ne']
      _ ≤ (2 / Real.pi) * (Real.pi - θ) := by gcongr; linarith
      _ ≤ Real.sin (Real.pi - θ) := Real.mul_le_sin (by linarith) (by linarith)

private lemma count_1d_le_22 (u : Fin 21 → ℝ × ℝ) (hu : ∀ i, (u i).1 ≠ 0) (flip : Bool) :
    {τ : Fin 21 → Bool | ∃ t : ℝ, ∀ i : Fin 21,
      if (τ i != flip) then 0 < (u i).1 * t + (u i).2 else (u i).1 * t + (u i).2 < 0}.ncard ≤ 22 := by
  classical
  let R0 : Finset ℝ := Finset.univ.image (fun i : Fin 21 => -(u i).2 / (u i).1)
  have hR0_card : R0.card ≤ 21 := by
    calc R0.card ≤ (Finset.univ : Finset (Fin 21)).card := Finset.card_image_le
      _ = 21 := by simp
  let Q : Set (Fin 21 → Bool) := {τ | ∃ t : ℝ, ∀ i : Fin 21,
    if (τ i != flip) then 0 < (u i).1 * t + (u i).2 else (u i).1 * t + (u i).2 < 0}
  let pick : (Fin 21 → Bool) → ℝ := fun τ => if h : τ ∈ Q then h.choose else 0
  let idx : (Fin 21 → Bool) → ℕ := fun τ => (R0.filter (fun r => r < pick τ)).card
  have hinj_q : Set.InjOn idx Q := by
    intro τ₁ h1 τ₂ h2 hceq
    have ht1 : ∀ i, if (τ₁ i != flip) then 0 < (u i).1 * pick τ₁ + (u i).2
        else (u i).1 * pick τ₁ + (u i).2 < 0 := by
      dsimp [pick]; rw [dif_pos h1]; exact h1.choose_spec
    have ht2 : ∀ i, if (τ₂ i != flip) then 0 < (u i).1 * pick τ₂ + (u i).2
        else (u i).1 * pick τ₂ + (u i).2 < 0 := by
      dsimp [pick]; rw [dif_pos h2]; exact h2.choose_spec
    have hord : ∀ (a b : Fin 21 → Bool),
        (∀ i, if (a i != flip) then 0 < (u i).1 * pick a + (u i).2 else (u i).1 * pick a + (u i).2 < 0) →
        (∀ i, if (b i != flip) then 0 < (u i).1 * pick b + (u i).2 else (u i).1 * pick b + (u i).2 < 0) →
        pick a ≤ pick b →
        (R0.filter (fun r => r < pick a)).card = (R0.filter (fun r => r < pick b)).card →
        a = b := by
      intro a b ha hb hle hc
      have hsub : R0.filter (fun r => r < pick a) ⊆ R0.filter (fun r => r < pick b) :=
        fun r hr => by simp only [Finset.mem_filter] at hr ⊢; exact ⟨hr.1, lt_of_lt_of_le hr.2 hle⟩
      have hfeq : R0.filter (fun r => r < pick a) = R0.filter (fun r => r < pick b) :=
        Finset.eq_of_subset_of_card_le hsub (le_of_eq hc.symm)
      ext i
      have hno : ∀ r : ℝ, pick a ≤ r → r ≤ pick b → (u i).1 * r + (u i).2 ≠ 0 := by
        intro r hr1 hr2 hz
        have hcos_ne : (u i).1 ≠ 0 := hu i
        have hr_eq : r = -(u i).2 / (u i).1 := by field_simp [hcos_ne]; linarith
        have hrR0 : r ∈ R0 := hr_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        have hr_ne_a : r ≠ pick a := by
          intro h; subst h; have := ha i; split_ifs at this <;> linarith
        have hr_ne_b : r ≠ pick b := by
          intro h; subst h; have := hb i; split_ifs at this <;> linarith
        have hrb : r ∈ R0.filter (fun s => s < pick b) :=
          Finset.mem_filter.mpr ⟨hrR0, lt_of_le_of_ne hr2 hr_ne_b⟩
        rw [← hfeq, Finset.mem_filter] at hrb; linarith
      have hss := affine_same_sign_of_no_root hle hno
      have hai := ha i; have hbi := hb i
      cases hfa : a i <;> cases hfb : b i <;> cases flip <;> simp [hfa, hfb] at hai hbi ⊢
      all_goals first | linarith [hss.1.mp hai] | linarith [hss.1.mpr hbi]
    rcases le_total (pick τ₁) (pick τ₂) with hle | hle
    · exact hord τ₁ τ₂ ht1 ht2 hle hceq
    · exact (hord τ₂ τ₁ ht2 ht1 hle hceq.symm).symm
  have hmaps : Set.MapsTo idx Q (Finset.range (R0.card + 1) : Set ℕ) := by
    intro τ _
    simp only [Finset.mem_coe, Finset.mem_range, idx]
    exact Nat.lt_succ_of_le (Finset.card_filter_le _ _)
  have hle := Set.ncard_le_ncard hmaps.image_subset (Finset.finite_toSet _)
  rw [Set.ncard_image_of_injOn hinj_q, Set.ncard_coe_finset, Finset.card_range] at hle
  change Q.ncard ≤ 22
  omega

private lemma prof_pair_inj (a1 b1 a2 b2 : Bool)
    (h1 : ¬ (a1 = false ∧ b1 = true)) (h2 : ¬ (a2 = false ∧ b2 = true))
    (heq : (if a1 = false then (0 : Fin 3) else if b1 = false then 1 else 2) =
      (if a2 = false then (0 : Fin 3) else if b2 = false then 1 else 2)) :
    a1 = a2 ∧ b1 = b2 := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> simp_all

private lemma lower_bound_21 :
    ∃ (u : Fin 21 → ℝ × ℝ) (a : Fin 21 → ℝ),
      myValidPairs (1 / 100) u a ∧ 839 ≤ myRegionCount (1 / 100) u a := by
  classical
  let θ : Fin 21 → ℝ := fun k => (k.1 : ℝ) * Real.pi / 21
  let u : Fin 21 → ℝ × ℝ := fun k => (Real.cos (θ k), Real.sin (θ k))
  let a : Fin 21 → ℝ := fun _ => -(1 / 200)
  have hpi := Real.pi_pos
  have hvalid : myValidPairs (1 / 100) u a := by
    refine ⟨fun i => ⟨Real.cos_sq_add_sin_sq (θ i), by norm_num [a], by norm_num [a]⟩, ?_⟩
    intro i j hij
    have hθ_ne : θ i ≠ θ j := by
      intro heq
      have : (i.1 : ℝ) = (j.1 : ℝ) := by dsimp [θ] at heq; nlinarith
      exact hij (Fin.ext (by exact_mod_cast this))
    constructor
    · intro hpair
      have hcos : Real.cos (θ i) = Real.cos (θ j) := congrArg (fun p => p.1.1) hpair
      have hi_mem : θ i ∈ Set.Icc 0 Real.pi := ⟨by dsimp [θ]; positivity, by
        have := i.2; dsimp [θ]; have : (i.1 : ℝ) ≤ 21 := by exact_mod_cast le_of_lt this
        nlinarith⟩
      have hj_mem : θ j ∈ Set.Icc 0 Real.pi := ⟨by dsimp [θ]; positivity, by
        have := j.2; dsimp [θ]; have : (j.1 : ℝ) ≤ 21 := by exact_mod_cast le_of_lt this
        nlinarith⟩
      exact hθ_ne (Real.injOn_cos hi_mem hj_mem hcos)
    · intro hpair
      have hsin : Real.sin (θ i) = -Real.sin (θ j) := congrArg (fun p => p.1.2) hpair
      have hsi : 0 ≤ Real.sin (θ i) := Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [θ]; positivity) (by
        have := i.2
        dsimp [θ]
        have : (i.1 : ℝ) ≤ 21 := by exact_mod_cast le_of_lt this
        nlinarith)
      have hsj : 0 ≤ Real.sin (θ j) := Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [θ]; positivity) (by
        have := j.2
        dsimp [θ]
        have : (j.1 : ℝ) ≤ 21 := by exact_mod_cast le_of_lt this
        nlinarith)
      have hsi0 : Real.sin (θ i) = 0 := by linarith
      have hsj0 : Real.sin (θ j) = 0 := by linarith
      have hzero : ∀ k : Fin 21, Real.sin (θ k) = 0 → k.1 = 0 := by
        intro k hk
        by_contra hne
        have hpos : 0 < θ k := by
          have : (0 : ℝ) < (k.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
          dsimp [θ]; positivity
        have hlt : θ k < Real.pi := by
          have : (k.1 : ℝ) < 21 := by exact_mod_cast k.2
          dsimp [θ]; nlinarith
        exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' hk
      exact hij (Fin.ext ((hzero i hsi0).trans (hzero j hsj0).symm))
  let L : Fin 42 → ℝ × ℝ × ℝ := fun k =>
    let i : Fin 21 := ⟨k.1 / 2, by omega⟩
    if k.1 % 2 = 0 then ((u i).1, (u i).2, -(1 / 200)) else ((u i).1, (u i).2, 1 / 200)
  have hL : ∀ k : Fin 42, isUnitChord (L k) := by
    intro k; dsimp [L]; split_ifs <;> exact ⟨Real.cos_sq_add_sin_sq _, by norm_num⟩
  have hpar_disj : ∀ p q : Fin 42, p ≠ q → ∀ x : ℝ × ℝ,
      evalLine (L p) x = 0 → evalLine (L q) x = 0 →
      (L p).2.1 * (L q).1 - (L p).1 * (L q).2.1 ≠ 0 := by
    intro p q hpq x hp hq
    let i : Fin 21 := ⟨p.1 / 2, by omega⟩
    let j : Fin 21 := ⟨q.1 / 2, by omega⟩
    have hij : i ≠ j := by
      intro heq
      have hdiv : p.1 / 2 = q.1 / 2 := congrArg Fin.val heq
      have hmod : p.1 % 2 ≠ q.1 % 2 := fun hm => hpq (Fin.ext (by omega))
      dsimp [L, evalLine] at hp hq
      have hp' : (⟨p.1 / 2, by omega⟩ : Fin 21) = ⟨q.1 / 2, by omega⟩ := Fin.ext hdiv
      rw [hp'] at hp
      split_ifs at hp hq <;> first | omega | linarith
    have hdet : (L p).2.1 * (L q).1 - (L p).1 * (L q).2.1 = Real.sin (θ i - θ j) := by
      rw [Real.sin_sub]
      dsimp [L, u, i, j]
      split_ifs <;> ring
    rw [hdet]
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := sin_diff_21_ge hlt
      have heq : θ i - θ j = -(((j.1 : ℝ) - (i.1 : ℝ)) * Real.pi / 21) := by dsimp [θ]; ring
      rw [heq, Real.sin_neg]; linarith
    · have := sin_diff_21_ge hgt
      have heq : θ i - θ j = ((i.1 : ℝ) - (j.1 : ℝ)) * Real.pi / 21 := by dsimp [θ]; ring
      rw [heq]; linarith
  have hno3 : ∀ p q r : Fin 42, p ≠ q → p ≠ r → q ≠ r →
      ∀ x : ℝ × ℝ, ¬ (evalLine (L p) x = 0 ∧ evalLine (L q) x = 0 ∧ evalLine (L r) x = 0) := by
    intro p q r hpq hpr hqr x ⟨hp, hq, hr⟩
    let i : Fin 21 := ⟨p.1 / 2, by omega⟩
    let j : Fin 21 := ⟨q.1 / 2, by omega⟩
    let k : Fin 21 := ⟨r.1 / 2, by omega⟩
    have hneq_strip : ∀ (a b : Fin 42), a ≠ b → evalLine (L a) x = 0 → evalLine (L b) x = 0 →
        (⟨a.1 / 2, by omega⟩ : Fin 21) ≠ ⟨b.1 / 2, by omega⟩ := by
      intro a b hab ha hb heq
      have hdiv : a.1 / 2 = b.1 / 2 := congrArg Fin.val heq
      have hmod : a.1 % 2 ≠ b.1 % 2 := fun hm => hab (Fin.ext (by omega))
      dsimp [L, evalLine] at ha hb
      rw [heq] at ha
      split_ifs at ha hb <;> first | omega | linarith
    have hij : i ≠ j := hneq_strip p q hpq hp hq
    have hik : i ≠ k := hneq_strip p r hpr hp hr
    have hjk : j ≠ k := hneq_strip q r hqr hq hr
    have hsq_eq : ∀ (idx : Fin 42), evalLine (L idx) x = 0 →
        (x.1 ^ 2 - x.2 ^ 2) * Real.cos (2 * θ ⟨idx.1 / 2, by omega⟩) +
        (2 * x.1 * x.2) * Real.sin (2 * θ ⟨idx.1 / 2, by omega⟩) =
        2 * (1 / 200 : ℝ) ^ 2 - (x.1 ^ 2 + x.2 ^ 2) := by
      intro idx hidx
      set α := θ ⟨idx.1 / 2, by omega⟩
      have hproj : (Real.cos α * x.1 + Real.sin α * x.2) ^ 2 = (1 / 200 : ℝ) ^ 2 := by
        dsimp [L, evalLine, u] at hidx
        split_ifs at hidx <;> nlinarith
      have hcos2 : Real.cos (2 * α) = 2 * Real.cos α ^ 2 - 1 := Real.cos_two_mul α
      have hsin2 : Real.sin (2 * α) = 2 * Real.sin α * Real.cos α := Real.sin_two_mul α
      have hpyth : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
      rw [hcos2, hsin2]
      linear_combination 2 * hproj - 2 * x.2 ^ 2 * hpyth
    have hx_pos : 0 < x.1 ^ 2 + x.2 ^ 2 := by
      have hproj : (Real.cos (θ i) * x.1 + Real.sin (θ i) * x.2) ^ 2 = (1 / 200 : ℝ) ^ 2 := by
        dsimp [L, evalLine, u, i] at hp; split_ifs at hp <;> nlinarith
      have hpyth := Real.cos_sq_add_sin_sq (θ i)
      nlinarith [sq_nonneg (Real.cos (θ i) * x.2 - Real.sin (θ i) * x.1)]
    have hAB : (x.1 ^ 2 - x.2 ^ 2) ≠ 0 ∨ (2 * x.1 * x.2) ≠ 0 := by
      by_contra h; push_neg at h
      have hsq : (x.1 ^ 2 - x.2 ^ 2) ^ 2 + (2 * x.1 * x.2) ^ 2 = (x.1 ^ 2 + x.2 ^ 2) ^ 2 := by ring
      rw [h.1, h.2] at hsq; nlinarith
    have hP_ne : ∀ a b : Fin 21, a ≠ b →
        (Real.cos (2 * θ a), Real.sin (2 * θ a)) ≠ (Real.cos (2 * θ b), Real.sin (2 * θ b)) := by
      intro a b hab heq
      have hcos : Real.cos (2 * θ a) = Real.cos (2 * θ b) := congrArg Prod.fst heq
      have hsin : Real.sin (2 * θ a) = Real.sin (2 * θ b) := congrArg Prod.snd heq
      have hcos_sub : Real.cos (2 * θ b - 2 * θ a) = 1 := by
        rw [Real.cos_sub, ← hcos, ← hsin, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq _
      have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
      wlog hlt : a.1 < b.1 generalizing a b
      · exact this b a hab.symm (by rw [heq]) hcos.symm hsin.symm (by rw [← Real.cos_neg]; convert hcos_sub using 2; ring) hne.symm (by omega)
      have hdiff_pos : 0 < 2 * θ b - 2 * θ a := by
        have : (a.1 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hlt
        dsimp [θ]; nlinarith
      have hdiff_lt : 2 * θ b - 2 * θ a < 2 * Real.pi := by
        have ha := a.2; have hb := b.2
        have : (b.1 : ℝ) - (a.1 : ℝ) < 21 := by exact_mod_cast (show (b.1 : ℤ) - (a.1 : ℤ) < 21 by omega)
        dsimp [θ]; nlinarith
      have hlt1 : Real.cos (2 * θ b - 2 * θ a) < 1 := by
        have hsin_sq : Real.sin ((2 * θ b - 2 * θ a) / 2) ≠ 0 := by
          exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
        have hcos2 := Real.cos_two_mul' ((2 * θ b - 2 * θ a) / 2)
        have h2 : 2 * ((2 * θ b - 2 * θ a) / 2) = 2 * θ b - 2 * θ a := by ring
        rw [h2, Real.cos_sq'] at hcos2
        nlinarith [sq_pos_of_ne_zero hsin_sq]
      linarith
    exact three_circle_line_impossible hAB
      (Real.cos_sq_add_sin_sq _) (Real.cos_sq_add_sin_sq _) (Real.cos_sq_add_sin_sq _)
      (hsq_eq p hp) (hsq_eq q hq) (hsq_eq r hr)
      (hP_ne i j hij) (hP_ne i k hik) (hP_ne j k hjk)
  have hinter_ge : 840 ≤ {pq : Fin 42 × Fin 42 | pq.1.1 < pq.2.1 ∧ interInDisk L pq.1 pq.2}.ncard := by
    let crossPairs := Finset.univ.filter (fun pq : Fin 42 × Fin 42 =>
      pq.1.1 < pq.2.1 ∧ pq.1.1 / 2 < pq.2.1 / 2)
    have hcross_card : crossPairs.card = 840 := crossPairs_card_840
    have hsub : (crossPairs : Set (Fin 42 × Fin 42)) ⊆
        {pq : Fin 42 × Fin 42 | pq.1.1 < pq.2.1 ∧ interInDisk L pq.1 pq.2} := by
      intro ⟨p, q⟩ hpq
      simp only [Finset.mem_coe, crossPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hpq
      refine ⟨hpq.1, ?_⟩
      let i : Fin 21 := ⟨p.1 / 2, by omega⟩
      let j : Fin 21 := ⟨q.1 / 2, by omega⟩
      have hij : i.1 < j.1 := hpq.2
      have hsin_ge := sin_diff_21_ge hij
      have hΔ : θ j - θ i = ((j.1 : ℝ) - (i.1 : ℝ)) * Real.pi / 21 := by dsimp [θ]; ring
      rw [← hΔ] at hsin_ge
      have hsin_pos : 0 < Real.sin (θ j - θ i) := by linarith
      set c₁ : ℝ := (L p).2.2
      set c₂ : ℝ := (L q).2.2
      have hc1 : |c₁| = 1 / 200 := by dsimp [c₁, L]; split_ifs <;> norm_num
      have hc2 : |c₂| = 1 / 200 := by dsimp [c₂, L]; split_ifs <;> norm_num
      let x : ℝ × ℝ :=
        ((c₁ * Real.sin (θ j) - c₂ * Real.sin (θ i)) / Real.sin (θ j - θ i),
         (c₂ * Real.cos (θ i) - c₁ * Real.cos (θ j)) / Real.sin (θ j - θ i))
      refine ⟨x, ?_, ?_, ?_⟩
      · have hnorm : x.1 ^ 2 + x.2 ^ 2 =
            (c₁ ^ 2 + c₂ ^ 2 - 2 * c₁ * c₂ * Real.cos (θ j - θ i)) / Real.sin (θ j - θ i) ^ 2 := by
          dsimp [x]
          rw [Real.cos_sub]
          have hpi1 := Real.cos_sq_add_sin_sq (θ i)
          have hpi2 := Real.cos_sq_add_sin_sq (θ j)
          field_simp [hsin_pos.ne']
          linear_combination c₂ ^ 2 * hpi1 + c₁ ^ 2 * hpi2
        rw [hnorm, div_lt_one (by positivity)]
        have hc1sq : c₁ ^ 2 = (1 / 200 : ℝ) ^ 2 := by rw [← sq_abs c₁, hc1]
        have hc2sq : c₂ ^ 2 = (1 / 200 : ℝ) ^ 2 := by rw [← sq_abs c₂, hc2]
        have hprod : |2 * c₁ * c₂ * Real.cos (θ j - θ i)| ≤ 2 * (1 / 200 : ℝ) ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hc1, hc2]
          have hcos1 := Real.abs_cos_le_one (θ j - θ i)
          calc 2 * (1 / 200 : ℝ) * (1 / 200) * |Real.cos (θ j - θ i)|
              ≤ 2 * (1 / 200) * (1 / 200) * 1 := by gcongr
            _ = 2 * (1 / 200) ^ 2 := by ring
        have htop : c₁ ^ 2 + c₂ ^ 2 - 2 * c₁ * c₂ * Real.cos (θ j - θ i) ≤ 4 * (1 / 200 : ℝ) ^ 2 := by
          linarith [(abs_le.mp hprod).1]
        have hbot : (2 / 21 : ℝ) ^ 2 ≤ Real.sin (θ j - θ i) ^ 2 := by gcongr
        have hnum : (4 * (1 / 200 : ℝ) ^ 2) < (2 / 21 : ℝ) ^ 2 := by norm_num
        linarith
      · have hLp : (L p).1 = Real.cos (θ i) ∧ (L p).2.1 = Real.sin (θ i) := by
          dsimp [L, u, i]; split_ifs <;> exact ⟨rfl, rfl⟩
        rw [evalLine, hLp.1, hLp.2]
        dsimp [x]; field_simp [hsin_pos.ne']
        rw [Real.sin_sub]; ring
      · have hLq : (L q).1 = Real.cos (θ j) ∧ (L q).2.1 = Real.sin (θ j) := by
          dsimp [L, u, j]; split_ifs <;> exact ⟨rfl, rfl⟩
        rw [evalLine, hLq.1, hLq.2]
        dsimp [x]; field_simp [hsin_pos.ne']
        rw [Real.sin_sub]; ring
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, hcross_card] at hle
    exact hle
  have hdisk_ge : 883 ≤ (diskSignSet L).ncard := by
    have := ncard_diskSignSet_ge 42 L hL hpar_disj hno3
    omega
  -- Bound the outside-all-strips sign vectors in diskSignSet L by 44!
  let Out : Set (Fin 42 → Bool) :=
    {σ ∈ diskSignSet L | ∀ i : Fin 21, ¬ (σ ⟨2 * i.1, by omega⟩ = true ∧ σ ⟨2 * i.1 + 1, by omega⟩ = false)}
  have hout_le : Out.ncard ≤ 44 := by
    let tauOf : (Fin 42 → Bool) → (Fin 21 → Bool) := fun σ i => σ ⟨2 * i.1, by omega⟩
    have hinj_tau : Set.InjOn tauOf Out := by
      intro σ₁ h1 σ₂ h2 heq
      ext k
      let i : Fin 21 := ⟨k.1 / 2, by omega⟩
      have hi_eq := congrFun heq i
      dsimp [tauOf] at hi_eq
      have hsame : ∀ σ ∈ Out, σ ⟨2 * i.1 + 1, by omega⟩ = σ ⟨2 * i.1, by omega⟩ := by
        intro σ hσ
        rcases hσ.1 with ⟨x, _, hxs⟩
        have h0 := hxs ⟨2 * i.1, by omega⟩
        have h1 := hxs ⟨2 * i.1 + 1, by omega⟩
        have hmod0 : (2 * i.1) % 2 = 0 := Nat.mul_mod_right 2 i.1
        have hdiv0 : (2 * i.1) / 2 = i.1 := by omega
        have hmod1 : (2 * i.1 + 1) % 2 ≠ 0 := by omega
        have hdiv1 : (2 * i.1 + 1) / 2 = i.1 := by omega
        dsimp [L, evalLine] at h0 h1
        simp only [hmod0, hdiv0, hmod1, hdiv1, ite_true, ite_false, Fin.eta] at h0 h1
        have hno1 := hσ.2 i
        cases ha0 : σ ⟨2 * i.1, by omega⟩ <;> cases ha1 : σ ⟨2 * i.1 + 1, by omega⟩
        · rfl
        · simp [ha0, ha1] at h0 h1; linarith
        · exact absurd ⟨ha0, ha1⟩ hno1
        · rfl
      by_cases hmod : k.1 % 2 = 0
      · have hk : k = ⟨2 * i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        rw [hk]; exact hi_eq
      · have hk : k = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        rw [hk, hsame σ₁ h1, hsame σ₂ h2]; exact hi_eq
    have htau_mem : ∀ σ ∈ Out,
        (∃ t : ℝ, ∀ i : Fin 21,
          if tauOf σ i then 0 < (u i).1 * t + (u i).2 else (u i).1 * t + (u i).2 < 0) ∨
        (∃ t : ℝ, ∀ i : Fin 21,
          if tauOf σ i then (u i).1 * t + (u i).2 < 0 else 0 < (u i).1 * t + (u i).2) := by
      intro σ hσ
      rcases hσ.1 with ⟨x, _, hxs⟩
      have hproj_sign : ∀ i : Fin 21,
          if tauOf σ i then 0 < (u i).1 * x.1 + (u i).2 * x.2
          else (u i).1 * x.1 + (u i).2 * x.2 < 0 := by
        intro i
        have h0 := hxs ⟨2 * i.1, by omega⟩
        have h1 := hxs ⟨2 * i.1 + 1, by omega⟩
        have hmod0 : (2 * i.1) % 2 = 0 := Nat.mul_mod_right 2 i.1
        have hdiv0 : (2 * i.1) / 2 = i.1 := by omega
        have hmod1 : (2 * i.1 + 1) % 2 ≠ 0 := by omega
        have hdiv1 : (2 * i.1 + 1) / 2 = i.1 := by omega
        dsimp [L, evalLine] at h0 h1
        simp only [hmod0, hdiv0, hmod1, hdiv1, ite_true, ite_false, Fin.eta] at h0 h1
        have hno1 := hσ.2 i
        dsimp [tauOf]
        by_cases ha0 : σ ⟨2 * i.1, by omega⟩ = true
        · have ha1 : σ ⟨2 * i.1 + 1, by omega⟩ = true := by
            by_contra h1f
            exact hno1 ⟨ha0, Bool.eq_false_iff.mpr h1f⟩
          simp only [ha0, ite_true]
          simp only [ha1, ite_true] at h1
          linarith
        · have ha0f : σ ⟨2 * i.1, by omega⟩ = false := Bool.eq_false_iff.mpr ha0
          simp only [ha0f, Bool.false_eq_true, ite_false] at h0 ⊢
          linarith
      -- Perturb x.2 if x.2 = 0!
      have hex_nz : ∃ y : ℝ × ℝ, y.2 ≠ 0 ∧ ∀ i : Fin 21,
          if tauOf σ i then 0 < (u i).1 * y.1 + (u i).2 * y.2
          else (u i).1 * y.1 + (u i).2 * y.2 < 0 := by
        by_cases hy0 : x.2 = 0
        · have h2 : ∀ i : Fin 21, ∀ᶠ ε in nhds (0 : ℝ),
              if tauOf σ i then 0 < (u i).1 * x.1 + (u i).2 * (x.2 + ε)
              else (u i).1 * x.1 + (u i).2 * (x.2 + ε) < 0 := by
            intro i
            have hc : Continuous (fun ε : ℝ => (u i).1 * x.1 + (u i).2 * (x.2 + ε)) := by fun_prop
            have hi := hproj_sign i
            cases hti : tauOf σ i <;> simp [hti] at hi ⊢
            · exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hi))
            · exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hi))
          obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (Filter.eventually_all.mpr h2)
          refine ⟨(x.1, x.2 + r / 2), by linarith, ?_⟩
          exact hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
        · exact ⟨x, hy0, hproj_sign⟩
      obtain ⟨y, hy2, hy_sign⟩ := hex_nz
      rcases lt_or_gt_of_ne hy2 with hneg | hpos
      · right
        refine ⟨y.1 / y.2, fun i => ?_⟩
        have hrew : (u i).1 * (y.1 / y.2) + (u i).2 = ((u i).1 * y.1 + (u i).2 * y.2) / y.2 := by
          field_simp [hy2]
        rw [hrew]
        have hi := hy_sign i
        cases hti : tauOf σ i <;> simp [hti] at hi ⊢
        · exact div_pos_of_neg_of_neg hi hneg
        · exact div_neg_of_pos_of_neg hi hneg
      · left
        refine ⟨y.1 / y.2, fun i => ?_⟩
        have hrew : (u i).1 * (y.1 / y.2) + (u i).2 = ((u i).1 * y.1 + (u i).2 * y.2) / y.2 := by
          field_simp [hy2]
        rw [hrew]
        have hi := hy_sign i
        cases hti : tauOf σ i <;> simp [hti] at hi ⊢
        · exact div_neg_of_neg_of_pos hi hpos
        · exact div_pos hi hpos
    let P_pos : Set (Fin 21 → Bool) :=
      {τ | ∃ t : ℝ, ∀ i : Fin 21, if τ i then 0 < (u i).1 * t + (u i).2 else (u i).1 * t + (u i).2 < 0}
    let P_neg : Set (Fin 21 → Bool) :=
      {τ | ∃ t : ℝ, ∀ i : Fin 21, if τ i then (u i).1 * t + (u i).2 < 0 else 0 < (u i).1 * t + (u i).2}
    have hpos_le : P_pos.ncard ≤ 22 := by
      have := count_1d_le_22 u cos_k_pi_div_21_ne_zero false; simpa [P_pos] using this
    have hneg_le : P_neg.ncard ≤ 22 := by
      have := count_1d_le_22 u cos_k_pi_div_21_ne_zero true
      convert this using 2
      ext τ; simp only [P_neg, Set.mem_setOf_eq]
      constructor <;> rintro ⟨t, ht⟩ <;> refine ⟨t, fun i => ?_⟩ <;> have := ht i <;>
        cases hti : τ i <;> simpa [hti] using this
    have hsub_tau : tauOf '' Out ⊆ P_pos ∪ P_neg := by
      rintro _ ⟨σ, hσ, rfl⟩; exact htau_mem σ hσ
    calc Out.ncard = (tauOf '' Out).ncard := (Set.ncard_image_of_injOn hinj_tau).symm
      _ ≤ (P_pos ∪ P_neg).ncard := Set.ncard_le_ncard hsub_tau (Set.toFinite _)
      _ ≤ P_pos.ncard + P_neg.ncard := Set.ncard_union_le P_pos P_neg
      _ ≤ 44 := by omega
  -- Map (diskSignSet L \ Out) injectively into the counted regions of myRegionCount (1 / 100) u a!
  let Rreg : Set (Fin 21 → Fin 3) :=
    {s | (∃ i, s i = 1) ∧
      ∃ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 < 1 ∧
        ∀ i, (s i = 0 ∧ myProj (u i) x < a i) ∨
          (s i = 1 ∧ a i < myProj (u i) x ∧ myProj (u i) x < a i + 1 / 100) ∨
          (s i = 2 ∧ a i + 1 / 100 < myProj (u i) x)}
  let toProf : (Fin 42 → Bool) → (Fin 21 → Fin 3) := fun σ i =>
    if σ ⟨2 * i.1, by omega⟩ = false then 0
    else if σ ⟨2 * i.1 + 1, by omega⟩ = false then 1
    else 2
  have hmaps_prof : Set.MapsTo toProf (diskSignSet L \ Out) Rreg := by
    rintro σ ⟨hσ, hnotOut⟩
    have hex1 : ∃ i : Fin 21, σ ⟨2 * i.1, by omega⟩ = true ∧ σ ⟨2 * i.1 + 1, by omega⟩ = false := by
      by_contra h; exact hnotOut ⟨hσ, fun i hi => h ⟨i, hi⟩⟩
    rcases hσ with ⟨x, hx, hxs⟩
    refine ⟨?_, x, hx, fun i => ?_⟩
    · obtain ⟨i, h0, h1⟩ := hex1
      exact ⟨i, by simp [toProf, h0, h1]⟩
    · have h0 := hxs ⟨2 * i.1, by omega⟩
      have h1 := hxs ⟨2 * i.1 + 1, by omega⟩
      have hmod0 : (2 * i.1) % 2 = 0 := Nat.mul_mod_right 2 i.1
      have hdiv0 : (2 * i.1) / 2 = i.1 := by omega
      have hmod1 : (2 * i.1 + 1) % 2 ≠ 0 := by omega
      have hdiv1 : (2 * i.1 + 1) / 2 = i.1 := by omega
      dsimp [L, evalLine] at h0 h1
      simp only [hmod0, hdiv0, hmod1, hdiv1, ite_true, ite_false, Fin.eta] at h0 h1
      dsimp [toProf, myProj, a]
      by_cases ha0 : σ ⟨2 * i.1, by omega⟩ = false
      · simp only [ha0, Bool.false_eq_true, ite_false] at h0
        left; exact ⟨by simp [ha0], by linarith⟩
      · have ha0t : σ ⟨2 * i.1, by omega⟩ = true := Bool.eq_true_of_not_eq_false ha0
        simp only [ha0t, ite_true] at h0
        by_cases ha1 : σ ⟨2 * i.1 + 1, by omega⟩ = false
        · simp only [ha1, Bool.false_eq_true, ite_false] at h1
          right; left; exact ⟨by simp [ha0, ha1], by linarith, by linarith⟩
        · have ha1t : σ ⟨2 * i.1 + 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false ha1
          simp only [ha1t, ite_true] at h1
          right; right; exact ⟨by simp [ha0, ha1], by linarith⟩
  have hinj_prof : Set.InjOn toProf (diskSignSet L \ Out) := by
    intro σ₁ h1 σ₂ h2 heq
    have hno_ft : ∀ σ ∈ diskSignSet L, ∀ i : Fin 21,
        ¬ (σ ⟨2 * i.1, by omega⟩ = false ∧ σ ⟨2 * i.1 + 1, by omega⟩ = true) := by
      rintro σ ⟨x, _, hxs⟩ i ⟨h0, h1⟩
      have hx0 := hxs ⟨2 * i.1, by omega⟩
      have hx1 := hxs ⟨2 * i.1 + 1, by omega⟩
      have hmod0 : (2 * i.1) % 2 = 0 := Nat.mul_mod_right 2 i.1
      have hdiv0 : (2 * i.1) / 2 = i.1 := by omega
      have hmod1 : (2 * i.1 + 1) % 2 ≠ 0 := by omega
      have hdiv1 : (2 * i.1 + 1) / 2 = i.1 := by omega
      dsimp [L, evalLine] at hx0 hx1
      simp only [hmod0, hdiv0, hmod1, hdiv1, ite_true, ite_false, Fin.eta, h0, h1,
        Bool.false_eq_true] at hx0 hx1
      linarith
    ext k
    let i : Fin 21 := ⟨k.1 / 2, by omega⟩
    have hi := congrFun heq i
    dsimp [toProf] at hi
    have hpair := prof_pair_inj _ _ _ _ (hno_ft σ₁ h1.1 i) (hno_ft σ₂ h2.1 i) hi
    by_cases hmod : k.1 % 2 = 0
    · have hk : k = ⟨2 * i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hk]; exact hpair.1
    · have hk : k = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hk]; exact hpair.2
  have hsub_out : Out ⊆ diskSignSet L := fun _ h => h.1
  have hsdiff : (diskSignSet L \ Out).ncard + Out.ncard = (diskSignSet L).ncard := by
    rw [← Set.ncard_union_eq disjoint_sdiff_self_left (Set.toFinite _) (Set.toFinite _),
      Set.diff_union_of_subset hsub_out]
  have hreg_ge : (diskSignSet L \ Out).ncard ≤ Rreg.ncard := by
    rw [← Set.ncard_image_of_injOn hinj_prof]
    exact Set.ncard_le_ncard hmaps_prof.image_subset (Set.toFinite _)
  refine ⟨u, a, hvalid, ?_⟩
  change 839 ≤ Rreg.ncard
  omega

end OMA.P_mo_386159

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386159.main) := by
  intro h
  have h' : ∀ n : ℕ, 0 < n → ∃ m : ℕ, ∀ d ∈ Set.Ioo (0 : ℝ) 1,
      IsGreatest {k : ℕ | ∃ (u : Fin n → ℝ × ℝ) (a : Fin n → ℝ),
        OMA.P_mo_386159.myValidPairs d u a ∧ OMA.P_mo_386159.myRegionCount d u a = k} m := h
  obtain ⟨m, hm⟩ := h' 21 (by omega)
  have hm_big := hm (4 / 5) (by norm_num)
  have hm_small := hm (1 / 100) (by norm_num)
  obtain ⟨u₁, a₁, hv₁, hrc₁⟩ := hm_big.1
  have hle : m ≤ 838 := hrc₁ ▸ OMA.P_mo_386159.upper_bound_21 u₁ a₁ hv₁
  obtain ⟨u₂, a₂, hv₂, hge⟩ := OMA.P_mo_386159.lower_bound_21
  have hle2 : OMA.P_mo_386159.myRegionCount (1 / 100) u₂ a₂ ≤ m :=
    hm_small.2 ⟨u₂, a₂, hv₂, rfl⟩
  omega

