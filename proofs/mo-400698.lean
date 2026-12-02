import OMAStatements.S_mo_400698

-- Credit: @Oceanswave

/-!
Counterexample for `t = 1` and all `n ≥ 14`: let `A` be the adjacency matrix of
the directed graph on `Fin n` with edges `0 → k → 9` (`1 ≤ k ≤ 8`) and the path
`9 → 10 → ⋯ → n - 1 → 0`, and let `B` add the single edge `9 → 0`.
Both `A` and `A + B` are irreducible binary matrices with disjoint supports.
A positive super-eigenvector `u` with `A *ᵥ u ≤ (3/2) • u` shows `radius A ≤ 3/2`,
while the characteristic equation `λ^(n - 7) - 8 λ^(n - 10) - 8 = 0` has a real
root `λ ∈ [2, 3]` with an explicit eigenvector of `A + B`, giving
`radius (A + B) ≥ 2`. Thus `|radius (A + B) - radius A| ≥ 1/2`, contradicting
any `O(1/n)` bound as `n → ∞`.
-/

namespace OMA.P400698

open Matrix OMA.S_mo_400698

def A (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if (i.val = 0 ∧ 1 ≤ j.val ∧ j.val ≤ 8) ∨
     (1 ≤ i.val ∧ i.val ≤ 8 ∧ j.val = 9) ∨
     (9 ≤ i.val ∧ i.val + 1 = j.val) ∨
     (i.val + 1 = n ∧ j.val = 0)
  then 1 else 0

def B (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if i.val = 9 ∧ j.val = 0 then 1 else 0

lemma binary_A (n : ℕ) : binary (A n) := by
  intro i j
  dsimp [A]
  split_ifs <;> simp

lemma binary_B (n : ℕ) : binary (B n) := by
  intro i j
  dsimp [B]
  split_ifs <;> simp

lemma nonneg_A (n : ℕ) (i j : Fin n) : 0 ≤ A n i j := by
  rcases binary_A n i j with h | h <;> linarith

lemma nonneg_B (n : ℕ) (i j : Fin n) : 0 ≤ B n i j := by
  rcases binary_B n i j with h | h <;> linarith

lemma disjoint_AB {n : ℕ} (hn : 14 ≤ n) (i j : Fin n) (hB : B n i j = 1) : A n i j = 0 := by
  have hij : i.val = 9 ∧ j.val = 0 := by
    by_contra h
    dsimp [B] at hB
    rw [if_neg h] at hB
    norm_num at hB
  dsimp [A]
  rw [if_neg]
  omega

lemma card_B {n : ℕ} (hn : 14 ≤ n) :
    Set.ncard {ij : Fin n × Fin n | B n ij.1 ij.2 = 1} ≤ 1 := by
  have hset : {ij : Fin n × Fin n | B n ij.1 ij.2 = 1} =
      {((⟨9, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n))} := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, B]
    constructor
    · intro h
      by_cases hcond : i.val = 9 ∧ j.val = 0
      · exact ⟨Fin.ext hcond.1, Fin.ext hcond.2⟩
      · rw [if_neg hcond] at h
        norm_num at h
    · rintro ⟨rfl, rfl⟩
      simp
  rw [hset, Set.ncard_singleton]

lemma isIrreducible_mono {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : M₁.IsIrreducible) (hnonneg : ∀ i j, 0 ≤ M₂ i j)
    (hle : ∀ i j, 0 < M₁ i j → 0 < M₂ i j) : M₂.IsIrreducible := by
  refine ⟨hnonneg, ?_⟩
  have liftPath : ∀ {a b : Fin n} (p : @Quiver.Path (Fin n) (Matrix.toQuiver M₁) a b),
      ∃ q : @Quiver.Path (Fin n) (Matrix.toQuiver M₂) a b,
        @Quiver.Path.length _ (Matrix.toQuiver M₂) _ _ q =
          @Quiver.Path.length _ (Matrix.toQuiver M₁) _ _ p := by
    intro a b p
    induction p with
    | nil => exact ⟨@Quiver.Path.nil _ (Matrix.toQuiver M₂) a, rfl⟩
    | cons p e ih =>
      rcases ih with ⟨q, hq⟩
      exact ⟨@Quiver.Path.cons _ (Matrix.toQuiver M₂) _ _ _ q ⟨hle _ _ e.down⟩, by
        simp [Quiver.Path.length, hq]⟩
  intro i j
  rcases h₁.connected i j with ⟨p, hp⟩
  rcases liftPath p with ⟨q, hq⟩
  exact ⟨q, by omega⟩

lemma isIrreducible_A {n : ℕ} (hn : 14 ≤ n) : (A n).IsIrreducible := by
  refine ⟨nonneg_A n, ?_⟩
  let _ : Quiver (Fin n) := Matrix.toQuiver (A n)
  let z : Fin n := ⟨0, by omega⟩
  let one : Fin n := ⟨1, by omega⟩
  let nine : Fin n := ⟨9, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have edge_0_mid : ∀ {j : Fin n}, 1 ≤ j.val → j.val ≤ 8 → (z ⟶ j) := fun h1 h8 =>
    ⟨by dsimp [A, z]; rw [if_pos (by omega)]; norm_num⟩
  have edge_mid_9 : ∀ {i : Fin n}, 1 ≤ i.val → i.val ≤ 8 → (i ⟶ nine) := fun h1 h8 =>
    ⟨by dsimp [A, nine]; rw [if_pos (by omega)]; norm_num⟩
  have edge_step : ∀ {k : ℕ} (hk9 : 9 ≤ k) (hkn : k + 1 < n),
      ((⟨k, by omega⟩ : Fin n) ⟶ ⟨k + 1, hkn⟩) := fun hk9 hkn =>
    ⟨by dsimp [A]; rw [if_pos (by omega)]; norm_num⟩
  have edge_last : last ⟶ z := ⟨by dsimp [A, last, z]; rw [if_pos (by omega)]; norm_num⟩
  have chain : ∀ (a b : ℕ) (ha9 : 9 ≤ a) (hab : a ≤ b) (hbn : b < n),
      Nonempty (Quiver.Path (⟨a, by omega⟩ : Fin n) ⟨b, hbn⟩) := by
    intro a b
    induction b with
    | zero => intro ha9 hab; omega
    | succ b ih =>
      intro ha9 hab hbn
      by_cases hEq : a = b + 1
      · subst hEq
        exact ⟨Quiver.Path.nil⟩
      · rcases ih ha9 (by omega) (by omega) with ⟨p⟩
        exact ⟨p.cons (edge_step (by omega) hbn)⟩
  have toZero : ∀ i : Fin n, ∃ p : Quiver.Path i z, 0 < p.length := by
    intro i
    by_cases h9 : 9 ≤ i.val
    · rcases chain i.val (n - 1) h9 (by omega) (by omega) with ⟨p⟩
      have hi : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
      rw [hi] at p
      exact ⟨p.cons edge_last, by simp⟩
    · by_cases h0 : i.val = 0
      · have hi : i = z := Fin.ext h0
        subst hi
        rcases chain 9 (n - 1) (le_refl 9) (by omega) (by omega) with ⟨p⟩
        let q := ((edge_0_mid (j := one) (by dsimp [one]; omega) (by dsimp [one]; omega)).toPath.comp
          (edge_mid_9 (i := one) (by dsimp [one]; omega) (by dsimp [one]; omega)).toPath).comp p
        exact ⟨q.cons edge_last, by simp⟩
      · rcases chain 9 (n - 1) (le_refl 9) (by omega) (by omega) with ⟨p⟩
        let q := (edge_mid_9 (i := i) (by omega) (by omega)).toPath.comp p
        exact ⟨q.cons edge_last, by simp⟩
  have fromZero : ∀ j : Fin n, Nonempty (Quiver.Path z j) := by
    intro j
    by_cases h0 : j.val = 0
    · have hj : j = z := Fin.ext h0
      subst hj
      exact ⟨Quiver.Path.nil⟩
    · by_cases h8 : j.val ≤ 8
      · exact ⟨(edge_0_mid (j := j) (by omega) h8).toPath⟩
      · rcases chain 9 j.val (le_refl 9) (by omega) j.isLt with ⟨p⟩
        have hj : (⟨j.val, j.isLt⟩ : Fin n) = j := Fin.ext rfl
        rw [hj] at p
        exact ⟨((edge_0_mid (j := one) (by dsimp [one]; omega) (by dsimp [one]; omega)).toPath.comp
          (edge_mid_9 (i := one) (by dsimp [one]; omega) (by dsimp [one]; omega)).toPath).comp p⟩
  intro i j
  rcases toZero i with ⟨p, hp⟩
  rcases fromZero j with ⟨q⟩
  exact ⟨p.comp q, by rw [Quiver.Path.length_comp]; omega⟩

lemma isIrreducible_AB {n : ℕ} (hn : 14 ≤ n) : (A n + B n).IsIrreducible :=
  isIrreducible_mono (isIrreducible_A hn)
    (fun i j => add_nonneg (nonneg_A n i j) (nonneg_B n i j))
    (fun i j hA => add_pos_of_pos_of_nonneg hA (nonneg_B n i j))

lemma card_mid {n : ℕ} (hn : 14 ≤ n) :
    (Finset.univ.filter (fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ 8)).card = 8 := by
  have h : Finset.univ.filter (fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ 8) =
      (Finset.Icc 1 8).attach.map
        ⟨fun k : {x // x ∈ Finset.Icc 1 8} =>
            (⟨k.1, by have := (Finset.mem_Icc.mp k.2).2; omega⟩ : Fin n), by
          intro a b hab
          exact Subtype.ext (congrArg Fin.val hab)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, true_and]
    constructor
    · intro hj
      exact ⟨⟨j.val, Finset.mem_Icc.mpr hj⟩, rfl⟩
    · rintro ⟨⟨k, hk⟩, rfl⟩
      exact Finset.mem_Icc.mp hk
  rw [h, Finset.card_map, Finset.card_attach]
  decide

lemma mulVec_A_zero {n : ℕ} (hn : 14 ≤ n) (w : Fin n → ℝ) (c : ℝ)
    (hc : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ 8 → w j = c) (i : Fin n) (hi : i.val = 0) :
    (A n *ᵥ w) i = 8 * c := by
  have hrow : ∀ j : Fin n, A n i j * w j = if 1 ≤ j.val ∧ j.val ≤ 8 then c else 0 := by
    intro j
    by_cases hj : 1 ≤ j.val ∧ j.val ≤ 8
    · have hA : A n i j = 1 := by
        dsimp [A]
        rw [if_pos]
        omega
      rw [hA, one_mul, if_pos hj, hc j hj.1 hj.2]
    · have hA : A n i j = 0 := by
        dsimp [A]
        rw [if_neg]
        omega
      rw [hA, zero_mul, if_neg hj]
  change ∑ j : Fin n, A n i j * w j = 8 * c
  simp_rw [hrow]
  rw [← Finset.sum_filter, Finset.sum_const, card_mid hn, nsmul_eq_mul]
  norm_num

lemma mulVec_A_mid {n : ℕ} (hn : 14 ≤ n) (w : Fin n → ℝ) (i : Fin n)
    (h1 : 1 ≤ i.val) (h8 : i.val ≤ 8) :
    (A n *ᵥ w) i = w ⟨9, by omega⟩ := by
  change ∑ j : Fin n, A n i j * w j = w ⟨9, by omega⟩
  rw [Finset.sum_eq_single ⟨9, by omega⟩]
  · have hA : A n i ⟨9, by omega⟩ = 1 := by
      dsimp [A]
      rw [if_pos]
      omega
    rw [hA, one_mul]
  · intro j _ hj
    have hj9 : j.val ≠ 9 := fun h => hj (Fin.ext h)
    have hA : A n i j = 0 := by
      dsimp [A]
      rw [if_neg]
      omega
    rw [hA, zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma mulVec_A_chain {n : ℕ} (w : Fin n → ℝ) (i : Fin n)
    (h9 : 9 ≤ i.val) (hlt : i.val + 1 < n) :
    (A n *ᵥ w) i = w ⟨i.val + 1, hlt⟩ := by
  change ∑ j : Fin n, A n i j * w j = w ⟨i.val + 1, hlt⟩
  rw [Finset.sum_eq_single ⟨i.val + 1, hlt⟩]
  · have hA : A n i ⟨i.val + 1, hlt⟩ = 1 := by
      dsimp [A]
      rw [if_pos]
      omega
    rw [hA, one_mul]
  · intro j _ hj
    have hj' : j.val ≠ i.val + 1 := fun h => hj (Fin.ext h)
    have hA : A n i j = 0 := by
      dsimp [A]
      rw [if_neg]
      omega
    rw [hA, zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma mulVec_A_last {n : ℕ} (hn : 14 ≤ n) (w : Fin n → ℝ) (i : Fin n)
    (hlast : i.val + 1 = n) :
    (A n *ᵥ w) i = w ⟨0, by omega⟩ := by
  change ∑ j : Fin n, A n i j * w j = w ⟨0, by omega⟩
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · have hA : A n i ⟨0, by omega⟩ = 1 := by
      dsimp [A]
      rw [if_pos]
      omega
    rw [hA, one_mul]
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    have hA : A n i j = 0 := by
      dsimp [A]
      rw [if_neg]
      omega
    rw [hA, zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma mulVec_B_nine {n : ℕ} (hn : 14 ≤ n) (w : Fin n → ℝ) (i : Fin n) (h9 : i.val = 9) :
    (B n *ᵥ w) i = w ⟨0, by omega⟩ := by
  change ∑ j : Fin n, B n i j * w j = w ⟨0, by omega⟩
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · have hB : B n i ⟨0, by omega⟩ = 1 := by
      dsimp [B]
      rw [if_pos]
      omega
    rw [hB, one_mul]
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    have hB : B n i j = 0 := by
      dsimp [B]
      rw [if_neg]
      omega
    rw [hB, zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma mulVec_B_ne_nine {n : ℕ} (w : Fin n → ℝ) (i : Fin n) (h9 : i.val ≠ 9) :
    (B n *ᵥ w) i = 0 := by
  change ∑ j : Fin n, B n i j * w j = 0
  refine Finset.sum_eq_zero fun j _ => ?_
  have hB : B n i j = 0 := by
    dsimp [B]
    rw [if_neg]
    omega
  rw [hB, zero_mul]

lemma spectralRadius_le_of_mulVec_le {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (u : Fin n → ℝ) (hu : ∀ i, 0 < u i) (r : ℝ) (_hr : 0 ≤ r)
    (hMu : ∀ i, (M *ᵥ u) i ≤ r * u i) :
    spectralRadius ℂ (M.map Complex.ofReal) ≤ ENNReal.ofReal r := by
  unfold spectralRadius
  refine iSup₂_le fun z hz => ?_
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at hz
  rcases hz with ⟨v, hv0, hv⟩
  have hMv : (M.map Complex.ofReal) *ᵥ v = z • v := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hv
    exact hv.symm
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ (fun i => ‖v i‖ / u i) hne with ⟨i₀, _, hi₀⟩
  have hMpos : 0 < ‖v i₀‖ / u i₀ := by
    have hvne : ∃ j, v j ≠ 0 := by
      by_contra h
      apply hv0
      ext j
      by_contra hj
      exact h ⟨j, hj⟩
    rcases hvne with ⟨j, hj⟩
    have hjpos : 0 < ‖v j‖ / u j := div_pos (norm_pos_iff.mpr hj) (hu j)
    exact lt_of_lt_of_le hjpos (hi₀ j (Finset.mem_univ j))
  let K : ℝ := ‖v i₀‖ / u i₀
  have hKu : ∀ j, ‖v j‖ ≤ K * u j := fun j =>
    (div_le_iff₀ (hu j)).mp (hi₀ j (Finset.mem_univ j))
  have hKi₀ : ‖v i₀‖ = K * u i₀ := (div_mul_cancel₀ ‖v i₀‖ (ne_of_gt (hu i₀))).symm
  have h1 : ‖z‖ * (K * u i₀) ≤ r * (K * u i₀) := by
    calc ‖z‖ * (K * u i₀)
        = ‖z * v i₀‖ := by rw [norm_mul, hKi₀]
      _ = ‖((M.map Complex.ofReal) *ᵥ v) i₀‖ := by rw [hMv]; rfl
      _ = ‖∑ j : Fin n, (M i₀ j : ℂ) * v j‖ := rfl
      _ ≤ ∑ j : Fin n, ‖(M i₀ j : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, M i₀ j * ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hM i₀ j)]
      _ ≤ ∑ j : Fin n, M i₀ j * (K * u j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hKu j) (hM i₀ j)
      _ = K * (M *ᵥ u) i₀ := by
          change ∑ j : Fin n, M i₀ j * (K * u j) = K * ∑ j : Fin n, M i₀ j * u j
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ K * (r * u i₀) := mul_le_mul_of_nonneg_left (hMu i₀) (le_of_lt hMpos)
      _ = r * (K * u i₀) := by ring
  have hzr : ‖z‖ ≤ r := le_of_mul_le_mul_right h1 (mul_pos hMpos (hu i₀))
  rw [ENNReal.coe_nnreal_eq]
  exact ENNReal.ofReal_le_ofReal hzr

lemma radius_A_le {n : ℕ} (hn : 14 ≤ n) : radius (A n) ≤ 3 / 2 := by
  let r : ℝ := 3 / 2
  let u : Fin n → ℝ := fun i =>
    if i.val = 0 then 8 / r ^ 2
    else if i.val ≤ 8 then 1 / r
    else r ^ (i.val - 9)
  have hu : ∀ i, 0 < u i := by
    intro i
    dsimp [u, r]
    split_ifs <;> positivity
  have hAu : ∀ i, (A n *ᵥ u) i ≤ r * u i := by
    intro i
    by_cases h0 : i.val = 0
    · rw [mulVec_A_zero hn u (1 / r) (fun j h1 h8 => by dsimp [u]; rw [if_neg (by omega), if_pos h8]) i h0]
      dsimp [u]
      rw [if_pos h0]
      norm_num [r]
    · by_cases h8 : i.val ≤ 8
      · rw [mulVec_A_mid hn u i (by omega) h8]
        simp only [u, h0, h8, show ¬ (9 : ℕ) = 0 by omega, show ¬ (9 : ℕ) ≤ 8 by omega, ↓reduceIte]
        norm_num [r]
      · by_cases hlt : i.val + 1 < n
        · rw [mulVec_A_chain u i (by omega) hlt]
          simp only [u, h0, h8, show ¬ (i.val + 1) = 0 by omega, show ¬ (i.val + 1) ≤ 8 by omega,
            ↓reduceIte, show i.val + 1 - 9 = (i.val - 9) + 1 by omega, pow_succ]
          linarith
        · have hlast : i.val + 1 = n := by omega
          rw [mulVec_A_last hn u i hlast]
          simp only [u, h0, h8, ↓reduceIte]
          have hpow : r ^ 5 ≤ r ^ (n - 9) :=
            pow_le_pow_right₀ (by norm_num [r] : (1 : ℝ) ≤ r) (by omega)
          have hpow_eq : r * r ^ (i.val - 9) = r ^ (n - 9) := by
            rw [show n - 9 = (i.val - 9) + 1 by omega, pow_succ]
            ring
          have hnum : 8 / r ^ 2 ≤ r ^ 5 := by norm_num [r]
          calc 8 / r ^ 2 ≤ r ^ 5 := hnum
            _ ≤ r ^ (n - 9) := hpow
            _ = r * r ^ (i.val - 9) := hpow_eq.symm
  have hsr := spectralRadius_le_of_mulVec_le (by omega) (A n) (nonneg_A n) u hu r
    (by norm_num [r]) hAu
  calc radius (A n)
      = (spectralRadius ℂ ((A n).map Complex.ofReal)).toReal := rfl
    _ ≤ (ENNReal.ofReal r).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsr
    _ = 3 / 2 := ENNReal.toReal_ofReal (by norm_num [r])

lemma two_le_radius_AB {n : ℕ} (hn : 14 ≤ n) : 2 ≤ radius (A n + B n) := by
  have hsr_top : spectralRadius ℂ ((A n + B n).map Complex.ofReal) ≠ ⊤ := by
    have hle := spectralRadius_le_of_mulVec_le (by omega) (A n + B n)
      (fun i j => add_nonneg (nonneg_A n i j) (nonneg_B n i j))
      (fun _ => (1 : ℝ)) (fun _ => by norm_num) 8 (by norm_num) (by
        intro i
        rw [Matrix.add_mulVec, Pi.add_apply]
        by_cases h0 : i.val = 0
        · rw [mulVec_A_zero hn (fun _ => 1) 1 (fun _ _ _ => rfl) i h0,
            mulVec_B_ne_nine _ i (by omega)]
          norm_num
        · by_cases h8 : i.val ≤ 8
          · rw [mulVec_A_mid hn _ i (by omega) h8, mulVec_B_ne_nine _ i (by omega)]
            norm_num
          · by_cases h9 : i.val = 9
            · rw [mulVec_A_chain _ i (by omega) (by omega), mulVec_B_nine hn _ i h9]
              norm_num
            · by_cases hlt : i.val + 1 < n
              · rw [mulVec_A_chain _ i (by omega) hlt, mulVec_B_ne_nine _ i h9]
                norm_num
              · rw [mulVec_A_last hn _ i (by omega), mulVec_B_ne_nine _ i h9]
                norm_num)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  let p : ℝ → ℝ := fun t => t ^ (n - 7) - 8 * t ^ (n - 10) - 8
  have h7 : n - 7 = (n - 10) + 3 := by omega
  have hp2 : p 2 ≤ 0 := by
    have : p 2 = -8 := by dsimp [p]; rw [h7, pow_add]; ring
    linarith
  have hp3 : 0 ≤ p 3 := by
    have h3 : p 3 = 19 * 3 ^ (n - 10) - 8 := by dsimp [p]; rw [h7, pow_add]; ring
    have hpow : (1 : ℝ) ≤ 3 ^ (n - 10) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
    linarith
  have hp_cont : ContinuousOn p (Set.Icc (2 : ℝ) 3) := by
    dsimp [p]
    fun_prop
  rcases intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3) hp_cont ⟨hp2, hp3⟩ with
    ⟨lam, ⟨hlam2, _⟩, hplam⟩
  let v : Fin n → ℝ := fun i =>
    if i.val = 0 then lam ^ (n - 8)
    else if i.val ≤ 8 then lam ^ (n - 10) + 1
    else if i.val = 9 then lam ^ (n - 9) + lam
    else lam ^ (i.val - 8)
  have hv_eq : (A n + B n) *ᵥ v = lam • v := by
    ext i
    rw [Matrix.add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : i.val = 0
    · rw [mulVec_A_zero hn v (lam ^ (n - 10) + 1)
          (fun j h1 h8 => by dsimp [v]; rw [if_neg (by omega), if_pos h8]) i h0,
        mulVec_B_ne_nine v i (by omega)]
      dsimp [v]
      rw [if_pos h0]
      have hpow : lam * lam ^ (n - 8) = lam ^ (n - 7) := by
        rw [show n - 7 = (n - 8) + 1 by omega, pow_succ]
        ring
      dsimp [p] at hplam
      linarith
    · by_cases h8 : i.val ≤ 8
      · rw [mulVec_A_mid hn v i (by omega) h8, mulVec_B_ne_nine v i (by omega)]
        dsimp only [v]
        simp only [h0, h8, show ¬ (9 : ℕ) = 0 by omega, show ¬ (9 : ℕ) ≤ 8 by omega,
          ↓reduceIte, show n - 9 = (n - 10) + 1 by omega, pow_succ]
        ring
      · by_cases h9 : i.val = 9
        · rw [mulVec_A_chain v i (by omega) (by omega), mulVec_B_nine hn v i h9]
          dsimp only [v]
          simp only [h9]
          norm_num
          rw [show n - 8 = (n - 9) + 1 by omega, pow_succ]
          ring
        · by_cases hlt : i.val + 1 < n
          · rw [mulVec_A_chain v i (by omega) hlt, mulVec_B_ne_nine v i h9]
            dsimp only [v]
            simp only [h0, h8, h9, show ¬ (i.val + 1) = 0 by omega, show ¬ (i.val + 1) ≤ 8 by omega,
              show ¬ (i.val + 1) = 9 by omega, ↓reduceIte,
              show i.val + 1 - 8 = (i.val - 8) + 1 by omega, pow_succ]
            ring
          · have hlast : i.val + 1 = n := by omega
            rw [mulVec_A_last hn v i hlast, mulVec_B_ne_nine v i h9]
            dsimp only [v]
            simp only [h0, h8, h9, ↓reduceIte,
              show n - 8 = (i.val - 8) + 1 by omega, pow_succ]
            ring
  let vc : Fin n → ℂ := fun i => (v i : ℂ)
  have hvc0 : vc ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨0, by omega⟩
    dsimp [vc, v] at hval
    have hlam0 : lam ≠ 0 := by linarith
    exact pow_ne_zero (n - 8) hlam0 (Complex.ofReal_eq_zero.mp hval)
  have hvc_ker : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) -
      (A n + B n).map Complex.ofReal) *ᵥ vc = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero]
    ext i
    have hi := congrFun hv_eq i
    rw [Pi.smul_apply, smul_eq_mul] at hi
    change (lam : ℂ) * (v i : ℂ) = ∑ j : Fin n, ((A n + B n) i j : ℂ) * (v j : ℂ)
    rw [← Complex.ofReal_mul, ← hi]
    simp [Matrix.mulVec, dotProduct]
  have hmem : (lam : ℂ) ∈ spectrum ℂ ((A n + B n).map Complex.ofReal) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨vc, hvc0, hvc_ker⟩
  have hle_enn : ENNReal.ofReal lam ≤ spectralRadius ℂ ((A n + B n).map Complex.ofReal) := by
    have h1 : (‖(lam : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ ((A n + B n).map Complex.ofReal) :=
      le_iSup₂ (α := ENNReal) (lam : ℂ) hmem
    have hnorm : (‖(lam : ℂ)‖₊ : ENNReal) = ENNReal.ofReal lam := by
      rw [ENNReal.coe_nnreal_eq]
      congr 1
      change ‖(lam : ℂ)‖ = lam
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rwa [hnorm] at h1
  have hlam_le : lam ≤ radius (A n + B n) := by
    calc lam
        = (ENNReal.ofReal lam).toReal := (ENNReal.toReal_ofReal (by linarith)).symm
      _ ≤ (spectralRadius ℂ ((A n + B n).map Complex.ofReal)).toReal :=
          ENNReal.toReal_mono hsr_top hle_enn
      _ = radius (A n + B n) := rfl
  linarith

end OMA.P400698

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_400698.main) := by
  intro h
  rcases h 1 with ⟨C, N, _, hbound⟩
  let n : ℕ := max (max N 14) (Nat.ceil (2 * C) + 1)
  have hN : N ≤ n := le_trans (le_max_left N 14) (le_max_left _ _)
  have hn14 : 14 ≤ n := le_trans (le_max_right N 14) (le_max_left _ _)
  have hspec := hbound n hN (OMA.P400698.A n) (OMA.P400698.B n)
    (OMA.P400698.binary_A n) (OMA.P400698.binary_B n)
    (OMA.P400698.isIrreducible_A hn14) (OMA.P400698.isIrreducible_AB hn14)
    (OMA.P400698.disjoint_AB hn14) (OMA.P400698.card_B hn14)
  have hA := OMA.P400698.radius_A_le hn14
  have hAB := OMA.P400698.two_le_radius_AB hn14
  have hdiff : (1 / 2 : ℝ) ≤ |OMA.S_mo_400698.radius (OMA.P400698.A n + OMA.P400698.B n) -
      OMA.S_mo_400698.radius (OMA.P400698.A n)| := by
    have hpos : (1 / 2 : ℝ) ≤ OMA.S_mo_400698.radius (OMA.P400698.A n + OMA.P400698.B n) -
        OMA.S_mo_400698.radius (OMA.P400698.A n) := by linarith
    exact le_trans hpos (le_abs_self _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2C_lt : 2 * C < (n : ℝ) := by
    have hceil : 2 * C ≤ (Nat.ceil (2 * C) : ℝ) := Nat.le_ceil (2 * C)
    have hle : Nat.ceil (2 * C) + 1 ≤ n := le_max_right _ _
    have hle' : (Nat.ceil (2 * C) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hle
    linarith
  have hfrac : C * ((1 : ℕ) : ℝ) / (n : ℝ) < 1 / 2 := by
    rw [Nat.cast_one, mul_one, div_lt_iff₀ hn_pos]
    linarith
  linarith
