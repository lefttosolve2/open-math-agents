import OMAStatements.S_mo_363373
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma zmod2_pow5_eq_one (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hM : M ^ 5 = 1) : M = 1 := by
  -- Every v ∈ Fix := {v | M *ᵥ v = v} forms an additive subgroup of (Fin 3 → ZMod 2), so |Fix| ∣ 8.
  -- Meanwhile every v ∉ Fix has orbit of size 5, so 5 ∣ (8 - |Fix|), forcing |Fix| = 8 and M = 1!
  let Fix : AddSubgroup (Fin 3 → ZMod 2) :=
    { carrier := {v | M.mulVec v = v}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv => by
        show M.mulVec (u + v) = u + v
        rw [Matrix.mulVec_add, hu, hv]
      neg_mem' := fun {u} hu => by
        show M.mulVec (-u) = -u
        rw [Matrix.mulVec_neg, hu] }
  have hdvd8 : Nat.card Fix ∣ 8 := by
    have h : Nat.card Fix ∣ Nat.card (Fin 3 → ZMod 2) :=
      ⟨Fix.index, (AddSubgroup.card_mul_index Fix).symm⟩
    have hcard : Nat.card (Fin 3 → ZMod 2) = 8 := by
      rw [Nat.card_eq_fintype_card]; decide
    rwa [hcard] at h
  -- Check orbit of any v ∉ Fix has 5 distinct elements (since 5 is prime)
  have horb5 : ∀ v : Fin 3 → ZMod 2, M.mulVec v ≠ v →
      ∀ a b : Fin 5, (M ^ (a : ℕ)).mulVec v = (M ^ (b : ℕ)).mulVec v → a = b := by
    intro v hv a b hab
    by_contra hne
    have hdiff_ne : ∃ d : ℕ, 0 < d ∧ d < 5 ∧ (M ^ d).mulVec v = v := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · refine ⟨b.val - a.val, by omega, by omega, ?_⟩
        have hsum : a.val + (b.val - a.val) = b.val := by omega
        have h1 : (M ^ (5 - a.val)).mulVec ((M ^ a.val).mulVec v) =
            (M ^ (5 - a.val)).mulVec ((M ^ b.val).mulVec v) := congrArg _ hab
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_add, ← pow_add] at h1
        have h5a : 5 - a.val + a.val = 5 := by omega
        have h5b : 5 - a.val + b.val = 5 + (b.val - a.val) := by omega
        rw [h5a, hM, Matrix.one_mulVec, h5b, pow_add, hM, one_mul] at h1
        exact h1.symm
      · refine ⟨a.val - b.val, by omega, by omega, ?_⟩
        have h1 : (M ^ (5 - b.val)).mulVec ((M ^ a.val).mulVec v) =
            (M ^ (5 - b.val)).mulVec ((M ^ b.val).mulVec v) := congrArg _ hab
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_add, ← pow_add] at h1
        have h5b : 5 - b.val + b.val = 5 := by omega
        have h5a : 5 - b.val + a.val = 5 + (a.val - b.val) := by omega
        rw [h5b, hM, Matrix.one_mulVec, h5a, pow_add, hM, one_mul] at h1
        exact h1
    rcases hdiff_ne with ⟨d, hdpos, hdlt, hdv⟩
    -- Since gcd(d, 5) = 1, there is k : ℕ with k * d ≡ 1 [MOD 5], so M *ᵥ v = v!
    have hexk : ∃ k : ℕ, k * d % 5 = 1 := by
      interval_cases d
      · exact ⟨1, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨4, by decide⟩
    rcases hexk with ⟨k, hk⟩
    have hpow_fix : ∀ m : ℕ, (M ^ (m * d)).mulVec v = v := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, pow_add, ← Matrix.mulVec_mulVec, hdv, ih]
    have hkd : M ^ (k * d) = M := by
      have hdiv : k * d = 5 * (k * d / 5) + 1 := by omega
      rw [hdiv, pow_add, pow_mul, hM, one_pow, one_mul, pow_one]
    have := hpow_fix k
    rw [hkd] at this
    exact hv this
  -- Actually: if there is ANY v ∉ Fix, then Fix has size ≤ 8 - 5 = 3, so |Fix| ∈ {1, 2}!
  -- Wait: if |Fix| = 1 or 2, then 8 - |Fix| ∈ {7, 6}, so there is a SECOND orbit disjoint from the first,
  -- giving ≥ 5 + 5 = 10 > 8 vectors, IMPOSSIBLE!!
  by_contra hMne
  have hex_notfix : ∃ v : Fin 3 → ZMod 2, M.mulVec v ≠ v := by
    by_contra hall
    push_neg at hall
    apply hMne
    ext i j
    have h := congrFun (hall (Pi.single j 1)) i
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using h
  obtain ⟨v₁, hv₁⟩ := hex_notfix
  let O₁ : Finset (Fin 3 → ZMod 2) := Finset.univ.image fun a : Fin 5 => (M ^ (a : ℕ)).mulVec v₁
  have hO₁_card : O₁.card = 5 := by
    rw [Finset.card_image_of_injective _ (horb5 v₁ hv₁), Finset.card_univ, Fintype.card_fin]
  have hO₁_disj : ∀ w ∈ O₁, M.mulVec w ≠ w := by
    intro w hw hfixw
    rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩
    have h1 : (M ^ ((a : ℕ) + 1)).mulVec v₁ = (M ^ (a : ℕ)).mulVec v₁ := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, hfixw]
    have h2 : (M ^ (5 - a.val)).mulVec ((M ^ (a.val + 1)).mulVec v₁) =
        (M ^ (5 - a.val)).mulVec ((M ^ a.val).mulVec v₁) := congrArg _ h1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_add, ← pow_add] at h2
    have h5a : 5 - a.val + a.val = 5 := by omega
    have h5a1 : 5 - a.val + (a.val + 1) = 5 + 1 := by omega
    rw [h5a, h5a1, pow_add, hM, one_mul, pow_one, Matrix.one_mulVec] at h2
    exact hv₁ h2
  have hFix_card : Nat.card Fix = (Finset.univ.filter fun w : Fin 3 → ZMod 2 => M.mulVec w = w).card := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ?_
    exact
      { toFun := fun ⟨w, hw⟩ => ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
        invFun := fun ⟨w, hw⟩ => ⟨w, (Finset.mem_filter.mp hw).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hFix_le3 : Nat.card Fix ≤ 3 := by
    have hsub : (Finset.univ.filter fun w => M.mulVec w = w) ⊆ Finset.univ \ O₁ := by
      intro w hw
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ w, fun hO => hO₁_disj w hO (Finset.mem_filter.mp hw).2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      show Fintype.card (Fin 3 → ZMod 2) = 8 by decide, hO₁_card] at h1
    omega
  have hFix_le2 : Nat.card Fix ≤ 2 := by
    rcases hdvd8 with ⟨q, hq⟩
    have hne3 : Nat.card Fix ≠ 3 := by intro h3; rw [h3] at hq; omega
    omega
  -- So |Fix ∪ O₁| ≤ 2 + 5 = 7 < 8, hence there exists v₂ ∉ Fix ∪ O₁!
  have hex_v2 : ∃ v₂ : Fin 3 → ZMod 2, M.mulVec v₂ ≠ v₂ ∧ v₂ ∉ O₁ := by
    by_contra hall
    push_neg at hall
    have hsub : (Finset.univ : Finset (Fin 3 → ZMod 2)) ⊆
        (Finset.univ.filter fun w => M.mulVec w = w) ∪ O₁ := by
      intro w _
      by_cases hw : M.mulVec w = w
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)
      · exact Finset.mem_union_right _ (hall w hw)
    have hcard := Finset.card_le_card hsub
    have hunion := Finset.card_union_le (Finset.univ.filter fun w => M.mulVec w = w) O₁
    have h8 : (Finset.univ : Finset (Fin 3 → ZMod 2)).card = 8 := by decide
    omega
  obtain ⟨v₂, hv₂, hv₂_not⟩ := hex_v2
  let O₂ : Finset (Fin 3 → ZMod 2) := Finset.univ.image fun a : Fin 5 => (M ^ (a : ℕ)).mulVec v₂
  have hO₂_card : O₂.card = 5 := by
    rw [Finset.card_image_of_injective _ (horb5 v₂ hv₂), Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint O₁ O₂ := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_image.mp hw1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hw2 with ⟨b, _, hEq⟩
    -- Then v₂ = M^(5 - b + a) v₁ ∈ O₁, contradiction!
    have h1 : (M ^ (5 - b.val)).mulVec ((M ^ b.val).mulVec v₂) =
        (M ^ (5 - b.val)).mulVec ((M ^ a.val).mulVec v₁) := congrArg _ hEq
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_add, ← pow_add] at h1
    have h5b : 5 - b.val + b.val = 5 := by omega
    rw [h5b, hM, Matrix.one_mulVec] at h1
    let c : Fin 5 := ⟨(5 - b.val + a.val) % 5, Nat.mod_lt _ (by omega)⟩
    have hc : M ^ (5 - b.val + a.val) = M ^ (c : ℕ) := by
      have hdiv : 5 - b.val + a.val = 5 * ((5 - b.val + a.val) / 5) + c.val := by
        dsimp only [c]; omega
      rw [hdiv, pow_add, pow_mul, hM, one_pow, one_mul]
    rw [hc] at h1
    exact hv₂_not (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, h1.symm⟩)
  have h10 : (O₁ ∪ O₂).card ≤ 8 := by
    calc (O₁ ∪ O₂).card ≤ (Finset.univ : Finset (Fin 3 → ZMod 2)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 8 := by decide
  rw [Finset.card_union_of_disjoint hdisj, hO₁_card, hO₂_card] at h10
  omega

private lemma no_order5_in_gl3z (A : Matrix (Fin 3) (Fin 3) ℤ) (hA5 : A ^ 5 = 1) : A = 1 := by
  by_contra hAne
  -- Show A ≡ 1 (mod 2) by zmod2_pow5_eq_one
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  have hM5 : (A.map φ) ^ 5 = 1 := by
    have h1 := congrArg (Matrix.map · φ) hA5
    simpa [Matrix.map_pow, Matrix.map_one] using h1
  have hM1 : A.map φ = 1 := zmod2_pow5_eq_one (A.map φ) hM5
  -- So 2 divides every entry of A - 1! Pick maximal k ≥ 1 such that 2^k divides all entries of A - 1.
  let D : Matrix (Fin 3) (Fin 3) ℤ := A - 1
  have hDne : ∃ i j : Fin 3, D i j ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hAne
    ext i j
    have := hall i j
    simp only [D, Matrix.sub_apply] at this
    omega
  -- Find the minimum 2-adic valuation over nonzero entries of D, using strong induction on ∑ |D i j|!
  have hmin_pow : ∃ k : ℕ, 1 ≤ k ∧ (∀ i j : Fin 3, (2 : ℤ) ^ k ∣ D i j) ∧
      ∃ i j : Fin 3, ¬ (2 : ℤ) ^ (k + 1) ∣ D i j := by
    have hdiv2 : ∀ i j : Fin 3, (2 : ℤ) ^ 1 ∣ D i j := by
      intro i j
      have h := congrFun (congrFun hM1 i) j
      simp only [Matrix.map_apply, Matrix.one_apply, φ] at h
      have hsub : ((A i j - (1 : Matrix (Fin 3) (Fin 3) ℤ) i j : ℤ) : ZMod 2) = 0 := by
        simp only [Int.coe_castRingHom] at h
        simp only [Int.cast_sub, Matrix.one_apply]
        split_ifs at h ⊢ <;> simp [h]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hsub
    obtain ⟨i₀, j₀, hne₀⟩ := hDne
    let S : Set ℕ := {k | ¬ (∀ i j : Fin 3, (2 : ℤ) ^ k ∣ D i j)}
    have hSne : S.Nonempty := by
      refine ⟨(D i₀ j₀).natAbs + 1, fun hall => ?_⟩
      have hd := hall i₀ j₀
      have hle : (2 : ℕ) ^ ((D i₀ j₀).natAbs + 1) ≤ (D i₀ j₀).natAbs := by
        have hdnat : (2 : ℕ) ^ ((D i₀ j₀).natAbs + 1) ∣ (D i₀ j₀).natAbs := by
          have := Int.natAbs_dvd_natAbs.mpr hd
          simpa using this
        exact Nat.le_of_dvd (Int.natAbs_pos.mpr hne₀) hdnat
      have hlt : (D i₀ j₀).natAbs < 2 ^ ((D i₀ j₀).natAbs + 1) := by
        have := Nat.lt_two_pow_self (n := (D i₀ j₀).natAbs + 1)
        omega
      omega
    classical
    let m := Nat.find hSne
    have hm_not : ¬ ∀ i j : Fin 3, (2 : ℤ) ^ m ∣ D i j := Nat.find_spec hSne
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt
      have hm_cases : m = 0 ∨ m = 1 := by omega
      rcases hm_cases with h0 | h1
      · apply hm_not; rw [h0]; intro i j; simp
      · apply hm_not; rw [h1]; exact hdiv2
    have hm_prev : ∀ i j : Fin 3, (2 : ℤ) ^ (m - 1) ∣ D i j := by
      by_contra hnot
      exact Nat.find_min hSne (by omega : m - 1 < m) hnot
    push_neg at hm_not
    refine ⟨m - 1, by omega, hm_prev, ?_⟩
    simpa [show m - 1 + 1 = m by omega] using hm_not
  rcases hmin_pow with ⟨k, hk1, hdiv, i₀, j₀, hndiv⟩
  let B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => D i j / (2 : ℤ) ^ k
  have hD_eq : D = ((2 : ℤ) ^ k) • B := by
    ext i j
    simp only [B, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (hdiv i j)).symm
  have hA_eq : A = 1 + ((2 : ℤ) ^ k) • B := by
    have : A = 1 + D := by simp [D]
    rw [this, hD_eq]
  -- Expand A^5 = (1 + t • B)^5 = 1 where t = 2^k
  let t : ℤ := (2 : ℤ) ^ k
  have h5 : 1 + (5 * t) • B + (10 * t ^ 2) • B ^ 2 + (10 * t ^ 3) • B ^ 3 +
      (5 * t ^ 4) • B ^ 4 + (t ^ 5) • B ^ 5 = 1 := by
    have hpow : (1 + t • B) ^ 5 = 1 := hA_eq ▸ hA5
    have hexp : (1 + t • B) ^ 5 =
        1 + (5 * t) • B + (10 * t ^ 2) • B ^ 2 + (10 * t ^ 3) • B ^ 3 +
        (5 * t ^ 4) • B ^ 4 + (t ^ 5) • B ^ 5 := by
      simp only [pow_succ, pow_zero, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      ring
    rwa [hexp] at hpow
  have h0_mat : (5 * t) • B + (10 * t ^ 2) • B ^ 2 + (10 * t ^ 3) • B ^ 3 +
      (5 * t ^ 4) • B ^ 4 + (t ^ 5) • B ^ 5 = 0 := by
    have := congrArg (fun M => M - 1) h5
    simpa [add_assoc] using this
  have h0_ij := congrFun (congrFun h0_mat i₀) j₀
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h0_ij
  have ht_ne : t ≠ 0 := by positivity
  have hdiv_t : 5 * B i₀ j₀ + t * (10 * (B ^ 2) i₀ j₀ + 10 * t * (B ^ 3) i₀ j₀ +
      5 * t ^ 2 * (B ^ 4) i₀ j₀ + t ^ 3 * (B ^ 5) i₀ j₀) = 0 := by
    apply mul_left_cancel₀ ht_ne
    linarith
  have h2t : (2 : ℤ) ∣ t := dvd_pow_self (2 : ℤ) (by omega : k ≠ 0)
  have h2B : (2 : ℤ) ∣ B i₀ j₀ := by
    rcases h2t with ⟨s, hs⟩
    set M := 10 * (B ^ 2) i₀ j₀ + 10 * t * (B ^ 3) i₀ j₀ +
        5 * t ^ 2 * (B ^ 4) i₀ j₀ + t ^ 3 * (B ^ 5) i₀ j₀
    have hlin : 5 * B i₀ j₀ + 2 * (s * M) = 0 := by
      have : 5 * B i₀ j₀ + (2 * s) * M = 0 := by rwa [hs] at hdiv_t
      linarith
    exact ⟨-(s * M) - 2 * B i₀ j₀, by linarith⟩
  apply hndiv
  rcases h2B with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hDij : D i₀ j₀ = t * B i₀ j₀ := (Int.mul_ediv_cancel' (hdiv i₀ j₀)).symm
  rw [hDij, hq]
  dsimp only [t]
  rw [pow_succ]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_363373.main := by
  rintro ⟨f, hf⟩
  let σ : Equiv.Perm (Fin 5) :=
    Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
  have hσ_sign : Equiv.Perm.sign σ = 1 := by decide
  let g : alternatingGroup (Fin 5) := ⟨σ, hσ_sign⟩
  have hg5 : g ^ 5 = 1 := by
    apply Subtype.ext
    change σ ^ 5 = 1
    decide
  have hg_ne1 : g ≠ 1 := by
    intro h1
    have hσ1 : σ = 1 := congrArg Subtype.val h1
    exact absurd hσ1 (by decide)
  let A : Matrix (Fin 3) (Fin 3) ℤ := (f g : Matrix (Fin 3) (Fin 3) ℤ)
  have hA5 : A ^ 5 = 1 := by
    have h1 : f g ^ 5 = 1 := by rw [← map_pow, hg5, map_one]
    have h2 := congrArg Units.val h1
    simpa [A] using h2
  have hA1 : A = 1 := no_order5_in_gl3z A hA5
  have hfg1 : f g = 1 := Units.ext hA1
  exact hg_ne1 (hf (hfg1.trans (map_one f).symm))
