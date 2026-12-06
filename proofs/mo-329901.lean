import OMAStatements.S_mo_329901

/-!
# Coset representatives of congruence subgroups via generator words (Proof)

We prove `OMA.S_mo_329901.main`.
First, `reduce M g = reduce M w` holds iff `g⁻¹ * w ∈ Gamma M` via `CongruenceSubgroup.Gamma_mem`.
Second, since `S^4 = 1` and `(S * T)^6 = 1`, both `S⁻¹` and `T⁻¹` lie in the submonoid
`M₀ = Submonoid.closure {S, T}`, and Euclidean reduction on `|g 1 0|` shows every `g ∈ SL(2, Z)`
lies in `M₀`. Finally, the finite sets `B k = ((candidates k).map (reduce M)).toFinset`
stabilize within `k < M^4` since `|SL(2, ZMod M)| ≤ M^4`, yielding `w ∈ candidates (M^4)` with
`reduce M w = reduce M g`, hence `w ∈ Gamma N` and `g⁻¹ * w ∈ Gamma M`.
-/

namespace OMA.P_mo_329901

open Matrix CongruenceSubgroup ModularGroup
open scoped MatrixGroups

private lemma reduce_eq_one_iff (M : ℕ) (γ : SL(2, ℤ)) :
    OMA.S_mo_329901.reduce M γ = 1 ↔ γ ∈ Gamma M := by
  rw [CongruenceSubgroup.Gamma_mem]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [OMA.S_mo_329901.reduce] using congr_arg (fun A : SL(2, ZMod M) => A 0 0) h
    · simpa [OMA.S_mo_329901.reduce] using congr_arg (fun A : SL(2, ZMod M) => A 0 1) h
    · simpa [OMA.S_mo_329901.reduce] using congr_arg (fun A : SL(2, ZMod M) => A 1 0) h
    · simpa [OMA.S_mo_329901.reduce] using congr_arg (fun A : SL(2, ZMod M) => A 1 1) h
  · rintro ⟨h00, h01, h10, h11⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simpa [OMA.S_mo_329901.reduce]

private lemma reduce_eq_iff_mem_Gamma (M : ℕ) (g w : SL(2, ℤ)) :
    OMA.S_mo_329901.reduce M g = OMA.S_mo_329901.reduce M w ↔ g⁻¹ * w ∈ Gamma M := by
  have h1 : OMA.S_mo_329901.reduce M g = OMA.S_mo_329901.reduce M w ↔
      OMA.S_mo_329901.reduce M (g⁻¹ * w) = 1 := by
    rw [map_mul, map_inv]
    constructor
    · intro h
      rw [h, inv_mul_cancel]
    · intro h
      have := congr_arg (OMA.S_mo_329901.reduce M g * ·) h
      simpa [mul_assoc] using this.symm
  exact h1.trans (reduce_eq_one_iff M (g⁻¹ * w))

private lemma sl_mul_apply (A B : SL(2, ℤ)) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  change ((A : Matrix (Fin 2) (Fin 2) ℤ) * (B : Matrix (Fin 2) (Fin 2) ℤ)) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma S_entries :
    (ModularGroup.S : SL(2, ℤ)) 0 0 = 0 ∧
    (ModularGroup.S : SL(2, ℤ)) 0 1 = -1 ∧
    (ModularGroup.S : SL(2, ℤ)) 1 0 = 1 ∧
    (ModularGroup.S : SL(2, ℤ)) 1 1 = 0 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private lemma S_pow_four : (ModularGroup.S : SL(2, ℤ)) ^ 4 = 1 := by decide

private lemma ST_pow_six : (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) ^ 6 = 1 := by decide

private lemma S_pow_two_entries :
    (ModularGroup.S ^ 2 : SL(2, ℤ)) 0 0 = -1 ∧
    (ModularGroup.S ^ 2 : SL(2, ℤ)) 0 1 = 0 ∧
    (ModularGroup.S ^ 2 : SL(2, ℤ)) 1 0 = 0 ∧
    (ModularGroup.S ^ 2 : SL(2, ℤ)) 1 1 = -1 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private lemma S_inv_eq : (ModularGroup.S : SL(2, ℤ))⁻¹ = ModularGroup.S ^ 3 := by
  refine inv_eq_of_mul_eq_one_right ?_
  calc
    ModularGroup.S * ModularGroup.S ^ 3 = ModularGroup.S ^ 4 := (pow_succ' _ 3).symm
    _ = 1 := S_pow_four

private lemma T_inv_eq :
    (ModularGroup.T : SL(2, ℤ))⁻¹ =
      (ModularGroup.S * ModularGroup.T) ^ 5 * ModularGroup.S := by
  refine inv_eq_of_mul_eq_one_left ?_
  calc
    ((ModularGroup.S * ModularGroup.T) ^ 5 * ModularGroup.S) * ModularGroup.T
      = (ModularGroup.S * ModularGroup.T) ^ 6 := by
          rw [mul_assoc, ← pow_succ]
    _ = 1 := ST_pow_six

private lemma T_zpow_entries (k : ℤ) :
    (ModularGroup.T ^ k : SL(2, ℤ)) 0 0 = 1 ∧
    (ModularGroup.T ^ k : SL(2, ℤ)) 0 1 = k ∧
    (ModularGroup.T ^ k : SL(2, ℤ)) 1 0 = 0 ∧
    (ModularGroup.T ^ k : SL(2, ℤ)) 1 1 = 1 := by
  have hT_ent : (ModularGroup.T : SL(2, ℤ)) 0 0 = 1 ∧ (ModularGroup.T : SL(2, ℤ)) 0 1 = 1 ∧
      (ModularGroup.T : SL(2, ℤ)) 1 0 = 0 ∧ (ModularGroup.T : SL(2, ℤ)) 1 1 = 1 :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hTinv_mat : (ModularGroup.T⁻¹ : SL(2, ℤ)) = ⟨!![1, -1; 0, 1], by decide⟩ := by
    refine inv_eq_of_mul_eq_one_left ?_
    decide
  have hTinv_ent : (ModularGroup.T⁻¹ : SL(2, ℤ)) 0 0 = 1 ∧ (ModularGroup.T⁻¹ : SL(2, ℤ)) 0 1 = -1 ∧
      (ModularGroup.T⁻¹ : SL(2, ℤ)) 1 0 = 0 ∧ (ModularGroup.T⁻¹ : SL(2, ℤ)) 1 1 = 1 := by
    rw [hTinv_mat]; exact ⟨by decide, by decide, by decide, by decide⟩
  have hpos : ∀ n : ℕ,
      (ModularGroup.T ^ n : SL(2, ℤ)) 0 0 = 1 ∧
      (ModularGroup.T ^ n : SL(2, ℤ)) 0 1 = n ∧
      (ModularGroup.T ^ n : SL(2, ℤ)) 1 0 = 0 ∧
      (ModularGroup.T ^ n : SL(2, ℤ)) 1 1 = 1 := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero]
      exact ⟨rfl, rfl, rfl, rfl⟩
    | succ n ih =>
      rw [pow_succ]
      obtain ⟨a00, a01, a10, a11⟩ := ih
      obtain ⟨t00, t01, t10, t11⟩ := hT_ent
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [sl_mul_apply, a00, a01, t00, t10]; ring
      · rw [sl_mul_apply, a00, a01, t01, t11]; push_cast; ring
      · rw [sl_mul_apply, a10, a11, t00, t10]; ring
      · rw [sl_mul_apply, a10, a11, t01, t11]; ring
  have hneg : ∀ n : ℕ,
      ((ModularGroup.T⁻¹) ^ n : SL(2, ℤ)) 0 0 = 1 ∧
      ((ModularGroup.T⁻¹) ^ n : SL(2, ℤ)) 0 1 = -(n : ℤ) ∧
      ((ModularGroup.T⁻¹) ^ n : SL(2, ℤ)) 1 0 = 0 ∧
      ((ModularGroup.T⁻¹) ^ n : SL(2, ℤ)) 1 1 = 1 := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero]
      exact ⟨rfl, rfl, rfl, rfl⟩
    | succ n ih =>
      rw [pow_succ]
      obtain ⟨a00, a01, a10, a11⟩ := ih
      obtain ⟨t00, t01, t10, t11⟩ := hTinv_ent
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [sl_mul_apply, a00, a01, t00, t10]; ring
      · rw [sl_mul_apply, a00, a01, t01, t11]; push_cast; ring
      · rw [sl_mul_apply, a10, a11, t00, t10]; ring
      · rw [sl_mul_apply, a10, a11, t01, t11]; ring
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using hpos n
  · rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
    exact hneg n

private lemma mem_submonoid_zpow_T (k : ℤ) :
    (ModularGroup.T ^ k : SL(2, ℤ)) ∈
      Submonoid.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
  let M₀ := Submonoid.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ))
  have hS : ModularGroup.S ∈ M₀ := Submonoid.subset_closure (by simp)
  have hT : ModularGroup.T ∈ M₀ := Submonoid.subset_closure (by simp)
  have hTinv : ModularGroup.T⁻¹ ∈ M₀ := by
    rw [T_inv_eq]
    exact M₀.mul_mem (M₀.pow_mem (M₀.mul_mem hS hT) 5) hS
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using M₀.pow_mem hT n
  · rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
    exact M₀.pow_mem hTinv n

private lemma mem_submonoid_SL2Z (g : SL(2, ℤ)) :
    g ∈ Submonoid.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
  let M₀ := Submonoid.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ))
  have hS : ModularGroup.S ∈ M₀ := Submonoid.subset_closure (by simp)
  have hSinv : ModularGroup.S⁻¹ ∈ M₀ := by
    rw [S_inv_eq]
    exact M₀.pow_mem hS 3
  have hmain : ∀ n : ℕ, ∀ g : SL(2, ℤ), (g 1 0).natAbs = n → g ∈ M₀ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro g hn
      by_cases hc : g 1 0 = 0
      · have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
          rw [← Matrix.det_fin_two]
          exact g.prop
        rw [hc, mul_zero, sub_zero] at hdet
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h00, h11⟩ | ⟨h00, h11⟩
        · have heq : g = ModularGroup.T ^ (g 0 1) := by
            obtain ⟨t00, t01, t10, t11⟩ := T_zpow_entries (g 0 1)
            ext i j
            fin_cases i <;> fin_cases j <;> simp [h00, h11, hc, t00, t01, t10, t11]
          rw [heq]
          exact mem_submonoid_zpow_T (g 0 1)
        · have heq : g = ModularGroup.S ^ 2 * ModularGroup.T ^ (-(g 0 1)) := by
            obtain ⟨t00, t01, t10, t11⟩ := T_zpow_entries (-(g 0 1))
            obtain ⟨s00, s01, s10, s11⟩ := S_pow_two_entries
            ext i j
            fin_cases i <;> fin_cases j
            · erw [sl_mul_apply, h00, s00, s01, t00, t10]; ring
            · erw [sl_mul_apply, s00, s01, t01, t11]; ring_nf; rfl
            · erw [sl_mul_apply, hc, s10, s11, t00, t10]; ring
            · erw [sl_mul_apply, h11, s10, s11, t01, t11]; ring
          rw [heq]
          exact M₀.mul_mem (M₀.pow_mem hS 2) (mem_submonoid_zpow_T (-(g 0 1)))
      · let m : ℤ := ((g 1 0).natAbs : ℤ)
        have hm_pos : 0 < m := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hc)
        let q₀ : ℤ := g 0 0 / m
        let q : ℤ := if 0 ≤ g 1 0 then q₀ else -q₀
        let g' : SL(2, ℤ) := ModularGroup.S * (ModularGroup.T ^ (-q) * g)
        have hrem : g 0 0 - q * g 1 0 = g 0 0 % m := by
          have hdef : g 0 0 % m = g 0 0 - m * q₀ := Int.emod_def (g 0 0) m
          have hqb : q * g 1 0 = m * q₀ := by
            rcases le_or_gt 0 (g 1 0) with hle | hlt
            · have hm_eq : m = g 1 0 := Int.natAbs_of_nonneg hle
              simp [q, hle, hm_eq, mul_comm]
            · have hm_eq : m = -(g 1 0) := Int.ofNat_natAbs_of_nonpos hlt.le
              have hnot : ¬ (0 ≤ g 1 0) := not_le.mpr hlt
              simp [q, hnot, hm_eq, mul_comm]
          linarith
        have hg'10 : g' 1 0 = g 0 0 % m := by
          obtain ⟨s00, s01, s10, s11⟩ := S_entries
          obtain ⟨t00, t01, t10, t11⟩ := T_zpow_entries (-q)
          have hSrow : g' 1 0 = (ModularGroup.T ^ (-q) * g) 0 0 := by
            dsimp only [g']
            rw [sl_mul_apply, s10, s11, one_mul, zero_mul, add_zero]
          have hTrow : (ModularGroup.T ^ (-q) * g) 0 0 = g 0 0 - q * g 1 0 := by
            rw [sl_mul_apply, t00, t01, one_mul]
            ring
          rw [hSrow, hTrow, hrem]
        have hlt : (g' 1 0).natAbs < n := by
          rw [hg'10, ← hn]
          have hnn : 0 ≤ g 0 0 % m := Int.emod_nonneg (g 0 0) hm_pos.ne'
          have hltm : g 0 0 % m < m := Int.emod_lt_of_pos (g 0 0) hm_pos
          dsimp only [m] at hnn hltm ⊢
          omega
        have hg'_mem : g' ∈ M₀ := ih (g' 1 0).natAbs hlt g' rfl
        have hfac : g = ModularGroup.T ^ q * (ModularGroup.S⁻¹ * g') := by
          simp only [g', inv_mul_cancel_left]
          rw [← mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero, one_mul]
        rw [hfac]
        exact M₀.mul_mem (mem_submonoid_zpow_T q) (M₀.mul_mem hSinv hg'_mem)
  exact hmain (g 1 0).natAbs g rfl

private lemma candidates_mono (k : ℕ) :
    ∀ w ∈ OMA.S_mo_329901.candidates k, w ∈ OMA.S_mo_329901.candidates (k + 1) := by
  intro w hw
  simp [OMA.S_mo_329901.candidates, hw]

private lemma candidates_mono_le {a b : ℕ} (hab : a ≤ b) :
    ∀ w ∈ OMA.S_mo_329901.candidates a, w ∈ OMA.S_mo_329901.candidates b := by
  induction hab with
  | refl => intro w hw; exact hw
  | step _ ih => intro w hw; exact candidates_mono _ w (ih w hw)

private lemma exists_candidate (M : ℕ) (hM : 0 < M) (g : SL(2, ℤ)) :
    ∃ w ∈ OMA.S_mo_329901.candidates (M ^ 4),
      OMA.S_mo_329901.reduce M w = OMA.S_mo_329901.reduce M g := by
  have : NeZero M := ⟨hM.ne'⟩
  let : DecidableEq (SL(2, ZMod M)) := Classical.decEq (SL(2, ZMod M))
  let B : ℕ → Finset (SL(2, ZMod M)) :=
    fun k => ((OMA.S_mo_329901.candidates k).map (OMA.S_mo_329901.reduce M)).toFinset
  have hB_mono : ∀ k : ℕ, B k ⊆ B (k + 1) := by
    intro k x hx
    simp only [B, List.mem_toFinset, List.mem_map] at hx ⊢
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨w, candidates_mono k w hw, rfl⟩
  have hB_card_le : ∀ k : ℕ, (B k).card ≤ M ^ 4 := by
    intro k
    have h1 : (B k).card ≤ Fintype.card (SL(2, ZMod M)) := Finset.card_le_univ (B k)
    have hinj : Function.Injective (fun A : SL(2, ZMod M) => fun p : Fin 2 × Fin 2 => A p.1 p.2) := by
      intro A₁ A₂ h
      ext i j
      exact congr_fun h (i, j)
    have h2 : Fintype.card (SL(2, ZMod M)) ≤ Fintype.card (Fin 2 × Fin 2 → ZMod M) :=
      Fintype.card_le_of_injective _ hinj
    have h3 : Fintype.card (Fin 2 × Fin 2 → ZMod M) = M ^ 4 := by
      simp [ZMod.card]
    omega
  have hB_stab : ∃ k : ℕ, k < M ^ 4 ∧ B (k + 1) = B k := by
    by_contra hall
    push Not at hall
    have hgrow : ∀ k : ℕ, k ≤ M ^ 4 → k + 1 ≤ (B k).card := by
      intro k hk
      induction k with
      | zero =>
        have h1 : (1 : SL(2, ZMod M)) ∈ B 0 := by
          simp [B, OMA.S_mo_329901.candidates]
        exact Finset.card_pos.mpr ⟨1, h1⟩
      | succ k ih =>
        have hlt : k < M ^ 4 := hk
        have hne : B (k + 1) ≠ B k := hall k hlt
        have hss : B k ⊂ B (k + 1) := ssubset_iff_subset_ne.mpr ⟨hB_mono k, hne.symm⟩
        have hlt_card : (B k).card < (B (k + 1)).card := Finset.card_lt_card hss
        have := ih (Nat.le_of_lt hlt)
        omega
    have := hgrow (M ^ 4) le_rfl
    have := hB_card_le (M ^ 4)
    omega
  obtain ⟨k, hk_lt, hk_eq⟩ := hB_stab
  have hclosed : ∀ a ∈ Submonoid.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)),
      ∀ y ∈ B k, OMA.S_mo_329901.reduce M a * y ∈ B k := by
    intro a ha
    induction ha using Submonoid.closure_induction with
    | mem x hx =>
      intro y hy
      rw [← hk_eq]
      simp only [B, List.mem_toFinset, List.mem_map] at hy ⊢
      obtain ⟨w, hw, rfl⟩ := hy
      rcases hx with rfl | rfl
      · refine ⟨ModularGroup.S * w, ?_, map_mul _ _ _⟩
        simp [OMA.S_mo_329901.candidates, hw]
      · refine ⟨ModularGroup.T * w, ?_, map_mul _ _ _⟩
        simp [OMA.S_mo_329901.candidates, hw]
    | one =>
      intro y hy
      simpa using hy
    | mul a b _ _ iha ihb =>
      intro y hy
      rw [map_mul, mul_assoc]
      exact iha _ (ihb y hy)
  have h1_mem : (1 : SL(2, ZMod M)) ∈ B k := by
    have h0 : (1 : SL(2, ZMod M)) ∈ B 0 := by simp [B, OMA.S_mo_329901.candidates]
    have hmem : ∀ w ∈ OMA.S_mo_329901.candidates 0, w ∈ OMA.S_mo_329901.candidates k :=
      candidates_mono_le (Nat.zero_le k)
    simp only [B, List.mem_toFinset, List.mem_map] at h0 ⊢
    obtain ⟨w, hw, heqw⟩ := h0
    exact ⟨w, hmem w hw, heqw⟩
  have hg_mem : OMA.S_mo_329901.reduce M g ∈ B k := by
    simpa using hclosed g (mem_submonoid_SL2Z g) 1 h1_mem
  simp only [B, List.mem_toFinset, List.mem_map] at hg_mem
  obtain ⟨w, hw, heqw⟩ := hg_mem
  exact ⟨w, candidates_mono_le hk_lt.le w hw, heqw⟩

end OMA.P_mo_329901

theorem OMA.solution : type_of% @OMA.S_mo_329901.main := by
  intro N M hM hNM
  refine ⟨?_, OMA.P_mo_329901.reduce_eq_iff_mem_Gamma M⟩
  intro g hg
  obtain ⟨w, hw_cand, hw_red⟩ := OMA.P_mo_329901.exists_candidate M hM g
  refine ⟨w, hw_cand, ?_, (OMA.P_mo_329901.reduce_eq_iff_mem_Gamma M g w).mp hw_red.symm⟩
  have hredN : OMA.S_mo_329901.reduce N g = OMA.S_mo_329901.reduce N w := by
    have hM_mod : g⁻¹ * w ∈ CongruenceSubgroup.Gamma M :=
      (OMA.P_mo_329901.reduce_eq_iff_mem_Gamma M g w).mp hw_red.symm
    have hN_mod : g⁻¹ * w ∈ CongruenceSubgroup.Gamma N := by
      rw [CongruenceSubgroup.Gamma_mem] at hM_mod ⊢
      obtain ⟨h00, h01, h10, h11⟩ := hM_mod
      have hcast : ∀ a : ℤ, (a : ZMod M) = 0 → (a : ZMod N) = 0 := by
        intro a ha
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha ⊢
        exact dvd_trans (Int.natCast_dvd_natCast.mpr hNM) ha
      have hcast1 : ∀ a : ℤ, (a : ZMod M) = 1 → (a : ZMod N) = 1 := by
        intro a ha
        have hsub : ((a - 1 : ℤ) : ZMod M) = 0 := by push_cast; simp [ha]
        have hsubN := hcast (a - 1) hsub
        push_cast at hsubN
        exact sub_eq_zero.mp hsubN
      exact ⟨hcast1 _ h00, hcast _ h01, hcast _ h10, hcast1 _ h11⟩
    exact (OMA.P_mo_329901.reduce_eq_iff_mem_Gamma N g w).mpr hN_mod
  have hg_one : OMA.S_mo_329901.reduce N g = 1 :=
    (OMA.P_mo_329901.reduce_eq_one_iff N g).mpr hg
  have hw_one : OMA.S_mo_329901.reduce N w = 1 := hredN.symm.trans hg_one
  exact (OMA.P_mo_329901.reduce_eq_one_iff N w).mp hw_one
