import OMAStatements.S_mo_457905
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open OMA.S_mo_457905

-- =========================================================================
-- Basic helpers for linear endomorphisms and Lie brackets
-- =========================================================================

private lemma endo_zero {V : Type} [AddCommGroup V] [Module ℝ V]
    {J : V → V} (hJ : IsLinearEndo J) : J 0 = 0 := by
  have h := hJ.2 0 0
  simpa using h

private lemma endo_neg {V : Type} [AddCommGroup V] [Module ℝ V]
    {J : V → V} (hJ : IsLinearEndo J) (x : V) : J (-x) = -J x := by
  have h := hJ.2 (-1) x
  simpa using h

private lemma endo_sub {V : Type} [AddCommGroup V] [Module ℝ V]
    {J : V → V} (hJ : IsLinearEndo J) (x y : V) : J (x - y) = J x - J y := by
  rw [sub_eq_add_neg, hJ.1, endo_neg hJ, sub_eq_add_neg]

private lemma lie_zero_left {V : Type} [AddCommGroup V] [Module ℝ V]
    {br : V → V → V} (hbr : IsLieBracket br) (y : V) : br 0 y = 0 := by
  have h := hbr.2.1 0 0 y
  simpa using h

private lemma lie_zero_right {V : Type} [AddCommGroup V] [Module ℝ V]
    {br : V → V → V} (hbr : IsLieBracket br) (x : V) : br x 0 = 0 := by
  have h := hbr.2.2.2.1 0 x 0
  simpa using h

private lemma lie_skew {V : Type} [AddCommGroup V] [Module ℝ V]
    {br : V → V → V} (hbr : IsLieBracket br) (x y : V) : br x y = -br y x := by
  have h := hbr.2.2.2.2.1 (x + y)
  rw [hbr.1, hbr.2.2.1, hbr.2.2.1, hbr.2.2.2.2.1 x, hbr.2.2.2.2.1 y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

-- =========================================================================
-- Part 1: Almost complex algebra & odd-dimension impossibility
-- =========================================================================

private lemma ac_algebra (V : Type) [AddCommGroup V] [Module ℝ V] (J : V → V)
    (hJ : IsAlmostComplex J) :
    Function.Bijective J ∧
    (∀ x : V, J (-J x) = x ∧ (-J (J x)) = x) ∧
    (∀ (c : ℝ) (v : V), J v = c • v → v = 0) := by
  have hinv : ∀ x : V, J (-J x) = x ∧ (-J (J x)) = x := by
    intro x
    refine ⟨?_, ?_⟩
    · rw [endo_neg hJ.1, hJ.2, neg_neg]
    · rw [hJ.2, neg_neg]
  refine ⟨⟨?_, ?_⟩, hinv, ?_⟩
  · intro x y hxy
    have h := congrArg (fun z => -J z) hxy
    rw [(hinv x).2, (hinv y).2] at h
    exact h
  · intro y
    exact ⟨-J y, (hinv y).1⟩
  · intro c v hcv
    have h1 : J (J v) = (c * c) • v := by
      rw [hcv, hJ.1.2, hcv, smul_smul]
    rw [hJ.2] at h1
    have hsum : (c * c + 1) • v = 0 := by
      rw [add_smul, one_smul, ← h1, neg_add_cancel]
    have hpos : c * c + 1 ≠ 0 := by
      have h0 : 0 ≤ c * c := mul_self_nonneg c
      exact ne_of_gt (add_pos_of_nonneg_of_pos h0 zero_lt_one)
    exact (smul_eq_zero.mp hsum).resolve_left hpos

private lemma eucl_sum_nonneg (n : ℕ) (x : Fin n → ℝ) :
    0 ≤ euclDot n x x ∧ (euclDot n x x = 0 → x = 0) := by
  have hgen : ∀ (s : Finset (Fin n)),
      0 ≤ ∑ i ∈ s, x i * x i ∧ ((∑ i ∈ s, x i * x i) = 0 → ∀ i ∈ s, x i * x i = 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have ha0 : 0 ≤ x a * x a := mul_self_nonneg (x a)
      rw [Finset.sum_insert ha]
      refine ⟨add_nonneg ha0 ih.1, ?_⟩
      intro hsum i hi
      have hzero : x a * x a = 0 ∧ ∑ j ∈ s, x j * x j = 0 :=
        (add_eq_zero_iff_of_nonneg ha0 ih.1).mp hsum
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hzero.1
      · exact ih.2 hzero.2 i his
  have hs := hgen Finset.univ
  refine ⟨hs.1, ?_⟩
  intro h0
  funext i
  exact mul_self_eq_zero.mp (hs.2 h0 i (Finset.mem_univ i))

private lemma symmDot_properties (n : ℕ) (J : (Fin n → ℝ) → (Fin n → ℝ))
    (hJ : IsAlmostComplex J) :
    (∀ u₁ u₂ v, symmetrizedDot n J (u₁ + u₂) v =
      symmetrizedDot n J u₁ v + symmetrizedDot n J u₂ v) ∧
    (∀ (c : ℝ) u v, symmetrizedDot n J (c • u) v = c * symmetrizedDot n J u v) ∧
    (∀ u v, symmetrizedDot n J u v = symmetrizedDot n J v u) ∧
    (∀ u, 0 ≤ symmetrizedDot n J u u) ∧
    (∀ u, symmetrizedDot n J u u = 0 ↔ u = 0) ∧
    (∀ u v, symmetrizedDot n J (J u) (J v) = symmetrizedDot n J u v) ∧
    (∀ u, symmetrizedDot n J u (J u) = 0) := by
  have heucl_add : ∀ x₁ x₂ y : Fin n → ℝ,
      euclDot n (x₁ + x₂) y = euclDot n x₁ y + euclDot n x₂ y := by
    intro x₁ x₂ y
    simp only [euclDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have heucl_smul : ∀ (c : ℝ) (x y : Fin n → ℝ),
      euclDot n (c • x) y = c * euclDot n x y := by
    intro c x y
    simp only [euclDot, Pi.smul_apply, smul_eq_mul, mul_assoc]
    have hgen : ∀ (s : Finset (Fin n)) (f : Fin n → ℝ),
        (∑ i ∈ s, c * f i) = c * ∑ i ∈ s, f i := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, mul_add]
    exact hgen Finset.univ _
  have heucl_symm : ∀ x y : Fin n → ℝ, euclDot n x y = euclDot n y x := by
    intro x y
    simp only [euclDot]
    congr 1; ext i; exact mul_comm (x i) (y i)
  have heucl_neg_l : ∀ x y : Fin n → ℝ, euclDot n (-x) y = -euclDot n x y := by
    intro x y
    have h := heucl_smul (-1) x y
    simpa using h
  have heucl_neg_r : ∀ x y : Fin n → ℝ, euclDot n x (-y) = -euclDot n x y := by
    intro x y
    rw [heucl_symm, heucl_neg_l, heucl_symm]
  have hJ_invar : ∀ u v, symmetrizedDot n J (J u) (J v) = symmetrizedDot n J u v := by
    intro u v
    simp only [symmetrizedDot, hJ.2, heucl_neg_l, heucl_neg_r, neg_neg, add_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_, hJ_invar, ?_⟩
  · intro u₁ u₂ v
    simp only [symmetrizedDot, hJ.1.1, heucl_add]
    ac_rfl
  · intro c u v
    simp only [symmetrizedDot, hJ.1.2, heucl_smul, mul_add]
  · intro u v
    simp only [symmetrizedDot, heucl_symm]
  · intro u
    exact add_nonneg (eucl_sum_nonneg n u).1 (eucl_sum_nonneg n (J u)).1
  · intro u
    constructor
    · intro h
      have h1 := (eucl_sum_nonneg n u).1
      have h2 := (eucl_sum_nonneg n (J u)).1
      have hzero : euclDot n u u = 0 ∧ euclDot n (J u) (J u) = 0 :=
        (add_eq_zero_iff_of_nonneg h1 h2).mp h
      exact (eucl_sum_nonneg n u).2 hzero.1
    · rintro rfl
      simp only [symmetrizedDot, endo_zero hJ.1, euclDot, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero]
  · intro u
    have h := hJ_invar u (J u)
    rw [hJ.2] at h
    have hneg : symmetrizedDot n J (J u) (-u) = -symmetrizedDot n J (J u) u := by
      simp only [symmetrizedDot, endo_neg hJ.1, heucl_neg_r]
      rw [neg_add]
    rw [hneg] at h
    have hsym : symmetrizedDot n J (J u) u = symmetrizedDot n J u (J u) := by
      simp only [symmetrizedDot, heucl_symm]
    rw [hsym] at h
    have h2 : symmetrizedDot n J u (J u) + symmetrizedDot n J u (J u) = 0 := by
      conv_lhs => rhs; rw [← h]
      exact add_neg_cancel _
    rw [← two_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma lin_indep_le_dim :
    ∀ (n r : ℕ) (v : Fin r → (Fin n → ℝ)),
      (∀ (c : Fin r → ℝ), (∑ i : Fin r, c i • v i) = 0 → c = 0) → r ≤ n := by
  intro n
  induction n with
  | zero =>
    intro r v hind
    by_contra hr
    have hr0 : 0 < r := Nat.pos_of_ne_zero (fun h => hr (by omega))
    let i0 : Fin r := ⟨0, hr0⟩
    let c : Fin r → ℝ := fun i => if i = i0 then 1 else 0
    have hsum : (∑ i : Fin r, c i • v i) = 0 := by
      funext j
      exact Fin.elim0 j
    have hc := hind c hsum
    have h1 := congrFun hc i0
    simp [c] at h1
  | succ n ih =>
    intro r v hind
    by_cases h0 : ∀ i : Fin r, v i 0 = 0
    · let v' : Fin r → (Fin n → ℝ) := fun i j => v i j.succ
      have hind' : ∀ (c : Fin r → ℝ), (∑ i : Fin r, c i • v' i) = 0 → c = 0 := by
        intro c hc
        apply hind c
        funext j
        cases j using Fin.cases with
        | zero =>
          have hsum : (∑ i : Fin r, c i • v i) 0 = ∑ i : Fin r, (c i • v i) 0 := by
            have hgen : ∀ (s : Finset (Fin r)) (f : Fin r → Fin (n + 1) → ℝ),
                (∑ i ∈ s, f i) 0 = ∑ i ∈ s, f i 0 := by
              intro s f
              induction s using Finset.induction_on with
              | empty => simp
              | @insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_apply, ihs]
            exact hgen Finset.univ _
          rw [hsum]
          apply Finset.sum_eq_zero
          intro i _
          simp only [Pi.smul_apply, smul_eq_mul, h0 i, mul_zero]
        | succ k =>
          have hsum1 : (∑ i : Fin r, c i • v i) k.succ = ∑ i : Fin r, (c i • v i) k.succ := by
            have hgen : ∀ (s : Finset (Fin r)) (f : Fin r → Fin (n + 1) → ℝ),
                (∑ i ∈ s, f i) k.succ = ∑ i ∈ s, f i k.succ := by
              intro s f
              induction s using Finset.induction_on with
              | empty => simp
              | @insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_apply, ihs]
            exact hgen Finset.univ _
          have hsum2 : (∑ i : Fin r, c i • v' i) k = ∑ i : Fin r, (c i • v' i) k := by
            have hgen : ∀ (s : Finset (Fin r)) (f : Fin r → Fin n → ℝ),
                (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
              intro s f
              induction s using Finset.induction_on with
              | empty => simp
              | @insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_apply, ihs]
            exact hgen Finset.univ _
          rw [hsum1]
          have hck := congrFun hc k
          rw [hsum2] at hck
          exact hck
      exact Nat.le_succ_of_le (ih r v' hind')
    · have hex : ∃ i₀ : Fin r, v i₀ 0 ≠ 0 := by
        by_contra h
        apply h0
        intro i
        by_contra hi
        exact h ⟨i, hi⟩
      obtain ⟨i₀, hi₀⟩ := hex
      cases r with
      | zero => omega
      | succ r' =>
        let emb : Fin r' → Fin (r' + 1) :=
          fun i => if i.1 < i₀.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
        have hemb_ne : ∀ i, emb i ≠ i₀ := by
          intro i h
          have hval := congrArg Fin.val h
          dsimp only [emb] at hval
          by_cases hlt : i.1 < i₀.1
          · rw [if_pos hlt] at hval; dsimp only at hval; omega
          · rw [if_neg hlt] at hval; dsimp only at hval; omega
        have hemb_inj : Function.Injective emb := by
          intro i₁ i₂ h
          have hval := congrArg Fin.val h
          dsimp only [emb] at hval
          apply Fin.ext
          by_cases h1 : i₁.1 < i₀.1 <;> by_cases h2 : i₂.1 < i₀.1
          · rw [if_pos h1, if_pos h2] at hval; exact hval
          · rw [if_pos h1, if_neg h2] at hval; dsimp only at hval; omega
          · rw [if_neg h1, if_pos h2] at hval; dsimp only at hval; omega
          · rw [if_neg h1, if_neg h2] at hval; dsimp only at hval; omega
        let w : Fin r' → (Fin n → ℝ) :=
          fun i j => v (emb i) j.succ - (v (emb i) 0 / v i₀ 0) * v i₀ j.succ
        have hind' : ∀ (c : Fin r' → ℝ), (∑ i : Fin r', c i • w i) = 0 → c = 0 := by
          intro c hc
          let cbig : Fin (r' + 1) → ℝ := fun k =>
            if hk : ∃ i, emb i = k then c (Classical.choose hk)
            else -(∑ i : Fin r', c i * (v (emb i) 0 / v i₀ 0))
          have hcbig_emb : ∀ i : Fin r', cbig (emb i) = c i := by
            intro i
            have hex_i : ∃ i', emb i' = emb i := ⟨i, rfl⟩
            simp only [cbig, dif_pos hex_i]
            congr 1
            exact hemb_inj (Classical.choose_spec hex_i)
          have hcbig_i0 : cbig i₀ = -(∑ i : Fin r', c i * (v (emb i) 0 / v i₀ 0)) := by
            have hnot : ¬ ∃ i, emb i = i₀ := fun ⟨i, hi⟩ => hemb_ne i hi
            simp only [cbig, dif_neg hnot]
          have hbij : ∀ k : Fin (r' + 1), k ≠ i₀ → ∃ i : Fin r', emb i = k := by
            intro k hk
            by_cases hlt : k.1 < i₀.1
            · refine ⟨⟨k.1, by omega⟩, ?_⟩
              apply Fin.ext
              dsimp only [emb]
              rw [if_pos hlt]
            · have hgt : i₀.1 < k.1 := by
                have hne : k.1 ≠ i₀.1 := fun h => hk (Fin.ext h)
                omega
              have hnot : ¬ (k.1 - 1 < i₀.1) := by omega
              refine ⟨⟨k.1 - 1, by omega⟩, ?_⟩
              apply Fin.ext
              dsimp only [emb]
              rw [if_neg hnot]
              dsimp only
              omega
          have hsum_split : ∀ (f : Fin (r' + 1) → ℝ),
              (∑ k : Fin (r' + 1), f k) = f i₀ + ∑ i : Fin r', f (emb i) := by
            intro f
            have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)
            rw [← h1]
            congr 1
            symm
            apply Finset.sum_nbij (fun i => emb i)
            · intro i _
              exact Finset.mem_erase.mpr ⟨hemb_ne i, Finset.mem_univ _⟩
            · intro i₁ _ i₂ _ h
              exact hemb_inj h
            · intro k hk
              have hk' := Finset.mem_erase.mp hk
              obtain ⟨i, hi⟩ := hbij k hk'.1
              exact ⟨i, Finset.mem_univ i, hi⟩
            · intro i _; rfl
          have hzero_big : (∑ k : Fin (r' + 1), cbig k • v k) = 0 := by
            funext j
            have hsum_coord : (∑ k : Fin (r' + 1), cbig k • v k) j =
                ∑ k : Fin (r' + 1), cbig k * v k j := by
              have hgen : ∀ (s : Finset (Fin (r' + 1))) (f : Fin (r' + 1) → Fin (n + 1) → ℝ),
                  (∑ k ∈ s, f k) j = ∑ k ∈ s, f k j := by
                intro s f
                induction s using Finset.induction_on with
                | empty => simp
                | @insert a s ha ihs =>
                  rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_apply, ihs]
              exact hgen Finset.univ _
            rw [hsum_coord, hsum_split]
            cases j using Fin.cases with
            | zero =>
              rw [hcbig_i0]
              have hcongr : (∑ i : Fin r', cbig (emb i) * v (emb i) 0) =
                  ∑ i : Fin r', c i * v (emb i) 0 := by
                congr 1; ext i; rw [hcbig_emb]
              rw [hcongr]
              have hcancel : (∑ i : Fin r', c i * (v (emb i) 0 / v i₀ 0)) * v i₀ 0 =
                  ∑ i : Fin r', c i * v (emb i) 0 := by
                have hgen : ∀ (s : Finset (Fin r')),
                    (∑ i ∈ s, c i * (v (emb i) 0 / v i₀ 0)) * v i₀ 0 =
                      ∑ i ∈ s, c i * v (emb i) 0 := by
                  intro s
                  induction s using Finset.induction_on with
                  | empty => simp
                  | @insert a s ha ihs =>
                    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mul, ihs,
                      mul_assoc, div_mul_cancel₀ _ hi₀]
                exact hgen Finset.univ
              rw [neg_mul, hcancel, neg_add_cancel]; rfl
            | succ m =>
              rw [hcbig_i0]
              have hcongr : (∑ i : Fin r', cbig (emb i) * v (emb i) m.succ) =
                  ∑ i : Fin r', c i * v (emb i) m.succ := by
                congr 1; ext i; rw [hcbig_emb]
              rw [hcongr]
              have hcm := congrFun hc m
              have hsum_w : (∑ i : Fin r', c i • w i) m = ∑ i : Fin r', c i * w i m := by
                have hgen : ∀ (s : Finset (Fin r')) (f : Fin r' → Fin n → ℝ),
                    (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m := by
                  intro s f
                  induction s using Finset.induction_on with
                  | empty => simp
                  | @insert a s ha ihs =>
                    rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_apply, ihs]
                exact hgen Finset.univ _
              rw [hsum_w] at hcm
              have hneg_sum : -(∑ i : Fin r', c i * (v (emb i) 0 / v i₀ 0)) * v i₀ m.succ +
                  ∑ i : Fin r', c i * v (emb i) m.succ =
                  ∑ i : Fin r', c i * w i m := by
                have hgen : ∀ (s : Finset (Fin r')),
                    -(∑ i ∈ s, c i * (v (emb i) 0 / v i₀ 0)) * v i₀ m.succ +
                      ∑ i ∈ s, c i * v (emb i) m.succ =
                    ∑ i ∈ s, c i * (v (emb i) m.succ - (v (emb i) 0 / v i₀ 0) * v i₀ m.succ) := by
                  intro s
                  induction s using Finset.induction_on with
                  | empty => simp
                  | @insert a s ha ihs =>
                    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
                      neg_add, add_mul, ← ihs, sub_eq_add_neg, mul_add, mul_neg, neg_mul, mul_assoc]
                    ac_rfl
                exact hgen Finset.univ
              rw [hneg_sum, hcm]; rfl
          have hbig_zero := hind cbig hzero_big
          funext i
          have hbi := congrFun hbig_zero (emb i)
          rw [hcbig_emb] at hbi
          exact hbi
        exact Nat.succ_le_succ (ih r' w hind')

private lemma odd_no_almost_complex (k : ℕ)
    (J : (Fin (2 * k + 1) → ℝ) → (Fin (2 * k + 1) → ℝ)) :
    ¬ IsAlmostComplex J := by
  intro hJ
  let n := 2 * k + 1
  let g := symmetrizedDot n J
  have hg := symmDot_properties n J hJ
  have hg_add : ∀ x y z, g (x + y) z = g x z + g y z := hg.1
  have hg_smul : ∀ (a : ℝ) x y, g (a • x) y = a * g x y := hg.2.1
  have hg_symm : ∀ x y, g x y = g y x := hg.2.2.1
  have hg_nonneg : ∀ x, 0 ≤ g x x := hg.2.2.2.1
  have hg_def : ∀ x, g x x = 0 ↔ x = 0 := hg.2.2.2.2.1
  have hg_J_inv : ∀ x y, g (J x) (J y) = g x y := hg.2.2.2.2.2.1
  have hg_J_orth : ∀ x, g x (J x) = 0 := hg.2.2.2.2.2.2
  have hg_sub : ∀ x y z, g (x - y) z = g x z - g y z := by
    intro x y z
    rw [sub_eq_add_neg, hg_add]
    have hneg : g (-y) z = -g y z := by
      have := hg_smul (-1) y z
      simpa using this
    rw [hneg, sub_eq_add_neg]
  have hg_sum : ∀ {r : ℕ} (s : Finset (Fin r)) (f : Fin r → Fin n → ℝ) (z : Fin n → ℝ),
      g (∑ i ∈ s, f i) z = ∑ i ∈ s, g (f i) z := by
    intro r s f z
    induction s using Finset.induction_on with
    | empty =>
      have h0 : g 0 z = 0 := by
        have := hg_smul 0 0 z
        simpa using this
      simp [h0]
    | @insert a s ha ihs =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hg_add, ihs]
  have hg_zero_r : ∀ x, g x 0 = 0 := by
    intro x
    rw [hg_symm]
    have := hg_smul 0 0 x
    simpa using this
  have hg_neg_r : ∀ x y, g x (-y) = -g x y := by
    intro x y
    rw [hg_symm]
    have hneg : g (-y) x = -g y x := by
      have := hg_smul (-1) y x
      simpa using this
    rw [hneg, hg_symm]
  have hg_J_skew : ∀ x y, g (J x) y = -g x (J y) := by
    intro x y
    have h := hg_J_inv x (J y)
    rw [hJ.2, hg_neg_r] at h
    exact neg_eq_iff_eq_neg.mp h
  let eVec : Fin n → (Fin n → ℝ) := fun i j => if j = i then 1 else 0
  have heVec_indep : ∀ (c : Fin n → ℝ), (∑ i : Fin n, c i • eVec i) = 0 → c = 0 := by
    intro c hc
    funext t
    have ht := congrFun hc t
    have hsum : (∑ i : Fin n, c i • eVec i) t = ∑ i : Fin n, c i * eVec i t := by
      have hgen : ∀ (s : Finset (Fin n)) (f : Fin n → Fin n → ℝ),
          (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_apply, ihs]
      exact hgen Finset.univ _
    rw [hsum, Finset.sum_eq_single t] at ht
    · simp only [eVec, if_pos rfl, mul_one] at ht
      exact ht
    · intro i _ hi
      simp only [eVec, if_neg (Ne.symm hi), mul_zero]
    · intro h; exact absurd (Finset.mem_univ t) h
  have hg_zero_l : ∀ y, g 0 y = 0 := by
    intro y
    rw [← zero_smul ℝ (0 : Fin n → ℝ), hg_smul, zero_mul]
  have hcover : ∀ (t : ℕ), t ≤ n →
      ∃ (m : ℕ) (u : Fin (2 * m) → (Fin n → ℝ)),
        (∀ i : Fin (2 * m), 0 < g (u i) (u i)) ∧
        (∀ i j : Fin (2 * m), i ≠ j → g (u i) (u j) = 0) ∧
        (∀ j : Fin m, u ⟨2 * j.1 + 1, by omega⟩ = J (u ⟨2 * j.1, by omega⟩)) ∧
        (∀ s : Fin n, s.1 < t →
          ∃ (c : Fin (2 * m) → ℝ), eVec s = ∑ i : Fin (2 * m), c i • u i) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun j => j.elim0, ?_⟩
      intro s hs
      omega
    | succ t ih =>
      intro htn
      obtain ⟨m, u, hupos, huorth, huJ, hcov⟩ := ih (Nat.le_of_succ_le htn)
      let st : Fin n := ⟨t, htn⟩
      let proj : Fin n → ℝ := ∑ i : Fin (2 * m), (g (eVec st) (u i) / g (u i) (u i)) • u i
      let rem : Fin n → ℝ := eVec st - proj
      have hrem_orth : ∀ j : Fin (2 * m), g rem (u j) = 0 := by
        intro j
        rw [hg_sub, hg_sum, Finset.sum_eq_single j]
        · rw [hg_smul, div_mul_cancel₀ _ (ne_of_gt (hupos j)), sub_self]
        · intro i _ hij
          rw [hg_smul, huorth i j hij, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      by_cases hrem0 : rem = 0
      · refine ⟨m, u, hupos, huorth, huJ, ?_⟩
        intro s hs
        by_cases hst : s.1 < t
        · exact hcov s hst
        · have hs_eq : s = st := Fin.ext (by dsimp only [st]; omega)
          rw [hs_eq]
          refine ⟨fun i => g (eVec st) (u i) / g (u i) (u i), ?_⟩
          exact sub_eq_zero.mp hrem0
      · have hnorm_pos : 0 < g rem rem := by
          have hge := hg.2.2.2.1 rem
          have hne : g rem rem ≠ 0 := fun h => hrem0 ((hg.2.2.2.2.1 rem).mp h)
          exact lt_of_le_of_ne hge hne.symm
        have hJrem_pos : 0 < g (J rem) (J rem) := by
          dsimp only [g]
          rw [hg.2.2.2.2.2.1]
          exact hnorm_pos
        have hrem_Jrem : g rem (J rem) = 0 := hg.2.2.2.2.2.2 rem
        have hJrem_orth : ∀ j : Fin (2 * m), g (J rem) (u j) = 0 := by
          intro j
          by_cases hj : j.1 % 2 = 0
          · let j0 : Fin m := ⟨j.1 / 2, by omega⟩
            have hj_eq : j = ⟨2 * j0.1, by omega⟩ := Fin.ext (by simp only [j0]; omega)
            rw [hj_eq]
            have h1 := hg_J_skew rem (u ⟨2 * j0.1, by omega⟩)
            rw [← huJ j0] at h1
            rw [h1, hrem_orth ⟨2 * j0.1 + 1, by omega⟩, neg_zero]
          · let j0 : Fin m := ⟨j.1 / 2, by omega⟩
            have hj_eq : j = ⟨2 * j0.1 + 1, by omega⟩ := Fin.ext (by simp only [j0]; omega)
            rw [hj_eq, huJ j0]
            dsimp only [g]
            rw [hg.2.2.2.2.2.1]
            exact hrem_orth ⟨2 * j0.1, by omega⟩
        let u' : Fin (2 * (m + 1)) → (Fin n → ℝ) := fun i =>
          if h : i.1 < 2 * m then u ⟨i.1, h⟩
          else if i.1 = 2 * m then rem else J rem
        refine ⟨m + 1, u', ?_, ?_, ?_, ?_⟩
        · intro i
          dsimp only [u']
          split_ifs with h1 h2
          · exact hupos ⟨i.1, h1⟩
          · exact hnorm_pos
          · exact hJrem_pos
        · intro i₁ i₂ hij
          by_cases h1a : i₁.1 < 2 * m <;> by_cases h2a : i₂.1 < 2 * m
          · simp only [u', dif_pos h1a, dif_pos h2a]
            exact huorth ⟨i₁.1, h1a⟩ ⟨i₂.1, h2a⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
          · by_cases h2b : i₂.1 = 2 * m
            · simp only [u', dif_pos h1a, dif_neg h2a, if_pos h2b]
              dsimp only [g]; rw [hg.2.2.1]; exact hrem_orth ⟨i₁.1, h1a⟩
            · simp only [u', dif_pos h1a, dif_neg h2a, if_neg h2b]
              dsimp only [g]; rw [hg.2.2.1]; exact hJrem_orth ⟨i₁.1, h1a⟩
          · by_cases h1b : i₁.1 = 2 * m
            · simp only [u', dif_neg h1a, if_pos h1b, dif_pos h2a]
              exact hrem_orth ⟨i₂.1, h2a⟩
            · simp only [u', dif_neg h1a, if_neg h1b, dif_pos h2a]
              exact hJrem_orth ⟨i₂.1, h2a⟩
          · by_cases h1b : i₁.1 = 2 * m <;> by_cases h2b : i₂.1 = 2 * m
            · exfalso; apply hij; apply Fin.ext; omega
            · simp only [u', dif_neg h1a, if_pos h1b, dif_neg h2a, if_neg h2b]
              exact hrem_Jrem
            · simp only [u', dif_neg h1a, if_neg h1b, dif_neg h2a, if_pos h2b]
              dsimp only [g]; rw [hg.2.2.1]; exact hrem_Jrem
            · exfalso; apply hij; apply Fin.ext; omega
        · intro j
          by_cases hjm : j.1 < m
          · have h1 : (2 * j.1 + 1) < 2 * m := by omega
            have h2 : (2 * j.1) < 2 * m := by omega
            simp only [u', dif_pos h1, dif_pos h2]
            exact huJ ⟨j.1, hjm⟩
          · have h1a : ¬ (2 * j.1 + 1 < 2 * m) := by omega
            have h1b : 2 * j.1 + 1 ≠ 2 * m := by omega
            have h2a : ¬ (2 * j.1 < 2 * m) := by omega
            have h2b : 2 * j.1 = 2 * m := by omega
            simp only [u', dif_neg h1a, if_neg h1b, dif_neg h2a, if_pos h2b]
        · intro s hs
          have hsum_split : ∀ (f : Fin (2 * (m + 1)) → Fin n → ℝ),
              (∑ i : Fin (2 * (m + 1)), f i) =
              (∑ i : Fin (2 * m), f ⟨i.1, by omega⟩) +
              f ⟨2 * m, by omega⟩ + f ⟨2 * m + 1, by omega⟩ := by
            intro f
            let i1 : Fin (2 * (m + 1)) := ⟨2 * m + 1, by omega⟩
            let i0 : Fin (2 * (m + 1)) := ⟨2 * m, by omega⟩
            have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i1)
            have hi0_mem : i0 ∈ (Finset.univ : Finset (Fin (2 * (m + 1)))).erase i1 :=
              Finset.mem_erase.mpr ⟨by intro h; have hv := congrArg Fin.val h; dsimp only [i0, i1] at hv; omega, Finset.mem_univ _⟩
            have h2 := Finset.add_sum_erase _ f hi0_mem
            have hrest : (∑ i ∈ ((Finset.univ : Finset (Fin (2 * (m + 1)))).erase i1).erase i0, f i) =
                ∑ i : Fin (2 * m), f ⟨i.1, by omega⟩ := by
              symm
              apply Finset.sum_nbij (fun i : Fin (2 * m) => (⟨i.1, by omega⟩ : Fin (2 * (m + 1))))
              · intro i _
                have hi_lt : i.1 < 2 * m := i.2
                refine Finset.mem_erase.mpr ⟨by intro h; have hv := congrArg Fin.val h; dsimp only [i0] at hv; omega, ?_⟩
                exact Finset.mem_erase.mpr ⟨by intro h; have hv := congrArg Fin.val h; dsimp only [i1] at hv; omega, Finset.mem_univ _⟩
              · intro a _ b _ h
                exact Fin.ext (Fin.mk.inj h)
              · intro x hx
                have hx_lt : x.1 < 2 * (m + 1) := x.2
                have hx1 := Finset.mem_erase.mp hx
                have hx2 := Finset.mem_erase.mp hx1.2
                have hne0 : x.1 ≠ 2 * m := fun h => hx1.1 (Fin.ext h)
                have hne1 : x.1 ≠ 2 * m + 1 := fun h => hx2.1 (Fin.ext h)
                exact ⟨⟨x.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
              · intro _ _; rfl
            rw [← h1, ← h2, hrest]
            abel
          by_cases hst : s.1 < t
          · obtain ⟨c, hc⟩ := hcov s hst
            refine ⟨fun i => if h : i.1 < 2 * m then c ⟨i.1, h⟩ else 0, ?_⟩
            rw [hsum_split]
            have hA : ¬ (2 * m < 2 * m) := by omega
            have hB : ¬ (2 * m + 1 < 2 * m) := by omega
            simp only [dif_neg hA, dif_neg hB, zero_smul, add_zero]
            rw [hc]
            congr 1; ext i
            simp only [i.2, dif_pos, u']
          · have hs_eq : s = st := Fin.ext (by dsimp only [st]; omega)
            rw [hs_eq]
            refine ⟨fun i => if h : i.1 < 2 * m then g (eVec st) (u ⟨i.1, h⟩) / g (u ⟨i.1, h⟩) (u ⟨i.1, h⟩)
              else if i.1 = 2 * m then 1 else 0, ?_⟩
            rw [hsum_split]
            have hA : ¬ (2 * m < 2 * m) := by omega
            have hB : ¬ (2 * m + 1 < 2 * m) := by omega
            have hC : 2 * m + 1 ≠ 2 * m := by omega
            have hEq : (2 * m : ℕ) = 2 * m := rfl
            have hc2m : (if h : (2 * m : ℕ) < 2 * m then g (eVec st) (u ⟨2 * m, h⟩) / g (u ⟨2 * m, h⟩) (u ⟨2 * m, h⟩)
                else if (2 * m : ℕ) = 2 * m then (1 : ℝ) else 0) = 1 := by
              rw [dif_neg hA, if_pos hEq]
            have hu2m : u' ⟨2 * m, by omega⟩ = rem := by
              dsimp only [u']; rw [dif_neg hA, if_pos hEq]
            have hc2m1 : (if h : 2 * m + 1 < 2 * m then g (eVec st) (u ⟨2 * m + 1, h⟩) / g (u ⟨2 * m + 1, h⟩) (u ⟨2 * m + 1, h⟩)
                else if 2 * m + 1 = 2 * m then (1 : ℝ) else 0) = 0 := by
              rw [dif_neg hB, if_neg hC]
            dsimp only
            rw [hc2m, hu2m, one_smul, hc2m1, zero_smul, add_zero]
            have hproj_eq : (∑ x : Fin (2 * m),
                (if h : x.1 < 2 * m then g (eVec st) (u ⟨x.1, h⟩) / g (u ⟨x.1, h⟩) (u ⟨x.1, h⟩)
                  else if x.1 = 2 * m then 1 else 0) • u' ⟨x.1, by omega⟩) = proj := by
              dsimp only [proj]
              congr 1; funext x
              dsimp only [u']
              simp only [x.2, dif_pos]
            have hrem_eq : eVec st = proj + rem := by
              rw [add_comm]
              exact (sub_add_cancel (eVec st) proj).symm
            rw [hproj_eq]
            exact hrem_eq
  obtain ⟨m, u, hupos, huorth, _huJ, hcov⟩ := hcover n (le_refl n)
  have hu_indep : ∀ (c : Fin (2 * m) → ℝ), (∑ i : Fin (2 * m), c i • u i) = 0 → c = 0 := by
    intro c hc
    funext j
    have h0 : g (∑ i : Fin (2 * m), c i • u i) (u j) = 0 := by
      rw [hc, hg_zero_l]
    rw [hg_sum, Finset.sum_eq_single j] at h0
    · rw [hg_smul] at h0
      exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt (hupos j))
    · intro i _ hij
      rw [hg_smul, huorth i j hij, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hle1 : 2 * m ≤ n := lin_indep_le_dim n (2 * m) u hu_indep
  -- Now prove n ≤ 2 * m using the coordinates c_s of eVec s in the u-basis!
  have hc_ex : ∀ s : Fin n, ∃ c : Fin (2 * m) → ℝ, eVec s = ∑ i : Fin (2 * m), c i • u i :=
    fun s => hcov s s.2
  let coeff : Fin n → (Fin (2 * m) → ℝ) := fun s => Classical.choose (hc_ex s)
  have hcoeff : ∀ s : Fin n, eVec s = ∑ i : Fin (2 * m), coeff s i • u i :=
    fun s => Classical.choose_spec (hc_ex s)
  have hcoeff_indep : ∀ (a : Fin n → ℝ), (∑ s : Fin n, a s • coeff s) = 0 → a = 0 := by
    intro a ha
    apply heVec_indep
    have heq : (∑ s : Fin n, a s • eVec s) = ∑ i : Fin (2 * m), (∑ s : Fin n, a s * coeff s i) • u i := by
      have h1 : (∑ s : Fin n, a s • eVec s) =
          ∑ s : Fin n, ∑ i : Fin (2 * m), (a s * coeff s i) • u i := by
        congr 1; funext s
        rw [hcoeff s]
        have hsmul : ∀ (t : Finset (Fin (2 * m))) (f : Fin (2 * m) → Fin n → ℝ),
            a s • (∑ i ∈ t, f i) = ∑ i ∈ t, a s • f i := by
          intro t f
          induction t using Finset.induction_on with
          | empty => simp
          | @insert x t hx iht => rw [Finset.sum_insert hx, Finset.sum_insert hx, smul_add, iht]
        rw [hsmul]
        congr 1; funext i; rw [smul_smul]
      have hsum_comm : ∀ (S : Finset (Fin n)) (f : Fin n → Fin (2 * m) → Fin n → ℝ),
          (∑ s ∈ S, ∑ i : Fin (2 * m), f s i) = ∑ i : Fin (2 * m), ∑ s ∈ S, f s i := by
        intro S f
        induction S using Finset.induction_on with
        | empty => simp
        | @insert x S hx ihS =>
          rw [Finset.sum_insert hx, ihS, ← Finset.sum_add_distrib]
          congr 1; funext i
          rw [Finset.sum_insert hx]
      rw [h1, hsum_comm Finset.univ]
      congr 1; funext i
      have hsum_smul : ∀ (t : Finset (Fin n)) (c : Fin n → ℝ) (v : Fin n → ℝ),
          (∑ s ∈ t, c s • v) = (∑ s ∈ t, c s) • v := by
        intro t c v
        induction t using Finset.induction_on with
        | empty => simp
        | @insert x t hx iht => rw [Finset.sum_insert hx, Finset.sum_insert hx, iht, add_smul]
      exact hsum_smul Finset.univ (fun s => a s * coeff s i) (u i)
    rw [heq]
    apply Finset.sum_eq_zero
    intro i _
    have hai : (∑ s : Fin n, a s • coeff s) i = 0 := congrFun ha i
    have hsum_i : (∑ s : Fin n, a s • coeff s) i = ∑ s : Fin n, a s * coeff s i := by
      have hgen : ∀ (t : Finset (Fin n)) (f : Fin n → Fin (2 * m) → ℝ),
          (∑ s ∈ t, f s) i = ∑ s ∈ t, f s i := by
        intro t f
        induction t using Finset.induction_on with
        | empty => simp
        | @insert x t hx iht => rw [Finset.sum_insert hx, Finset.sum_insert hx, Pi.add_apply, iht]
      exact hgen Finset.univ _
    rw [hsum_i] at hai
    rw [hai, zero_smul]
  have hle2 : n ≤ 2 * m := lin_indep_le_dim (2 * m) n coeff hcoeff_indep
  omega

-- =========================================================================
-- Part 2: Nijenhuis tensor identities & automatic 2D integrability
-- =========================================================================

private lemma nijenhuis_identities
    (V : Type) [AddCommGroup V] [Module ℝ V]
    (br : V → V → V) (J : V → V)
    (hbr : IsLieBracket br) (hJ : IsAlmostComplex J) :
    (∀ x y : V, nijenhuis br J x y = -nijenhuis br J y x) ∧
    (∀ x : V, nijenhuis br J x x = 0) ∧
    (∀ x y : V, nijenhuis br J (J x) y = -J (nijenhuis br J x y)) ∧
    (∀ x y : V, nijenhuis br J x (J y) = -J (nijenhuis br J x y)) ∧
    (∀ x : V, ∀ (a b : ℝ), nijenhuis br J x (a • x + b • J x) = 0) := by
  have hskew : ∀ x y : V, nijenhuis br J x y = -nijenhuis br J y x := by
    intro x y
    simp only [nijenhuis]
    rw [lie_skew hbr (J x) (J y), lie_skew hbr (J x) y, lie_skew hbr x (J y), lie_skew hbr x y]
    simp only [endo_neg hJ.1, sub_eq_add_neg, neg_add, neg_neg]
    ac_rfl
  have hdiag : ∀ x : V, nijenhuis br J x x = 0 := by
    intro x
    have h := hskew x x
    have h2 : nijenhuis br J x x + nijenhuis br J x x = 0 := by
      conv_lhs => rhs; rw [h]
      exact add_neg_cancel _
    have hns : (2 : ℝ) • nijenhuis br J x x = 0 := by
      rw [two_smul]
      exact h2
    exact (smul_eq_zero.mp hns).resolve_left two_ne_zero
  have hJleft : ∀ x y : V, nijenhuis br J (J x) y = -J (nijenhuis br J x y) := by
    intro x y
    simp only [nijenhuis, hJ.2]
    have h1 : br (-x) (J y) = -br x (J y) := by
      have := hbr.2.1 (-1) x (J y)
      simpa using this
    have h2 : br (-x) y = -br x y := by
      have := hbr.2.1 (-1) x y
      simpa using this
    rw [h1, h2, endo_neg hJ.1, endo_sub hJ.1, endo_sub hJ.1, endo_sub hJ.1, hJ.2, hJ.2]
    abel
  have hJright : ∀ x y : V, nijenhuis br J x (J y) = -J (nijenhuis br J x y) := by
    intro x y
    rw [hskew x (J y), hJleft y x, neg_neg, hskew y x, endo_neg hJ.1]
  have hbilin_r : ∀ x y₁ y₂ : V,
      nijenhuis br J x (y₁ + y₂) = nijenhuis br J x y₁ + nijenhuis br J x y₂ := by
    intro x y₁ y₂
    simp only [nijenhuis, hJ.1.1, hbr.2.2.1]
    simp only [sub_eq_add_neg, neg_add]
    ac_rfl
  have hsmul_r : ∀ (c : ℝ) (x y : V),
      nijenhuis br J x (c • y) = c • nijenhuis br J x y := by
    intro c x y
    simp only [nijenhuis, hJ.1.2, hbr.2.2.2.1, smul_sub]
  refine ⟨hskew, hdiag, hJleft, hJright, ?_⟩
  intro x a b
  rw [hbilin_r, hsmul_r, hsmul_r, hdiag x, smul_zero, zero_add, hJright x x, hdiag x,
    endo_zero hJ.1, neg_zero, smul_zero]

-- =========================================================================
-- Part 3: Complexified (1,0)-involution equivalence & differential Nijenhuis
-- =========================================================================

private lemma complex_involution_eq
    (V : Type) [AddCommGroup V] [Module ℝ V]
    (br : V → V → V) (J : V → V)
    (_hbr : IsLieBracket br) (hJ : IsAlmostComplex J) :
    ∀ x y : V,
      (complexBracketParts br J x y).1 + J (complexBracketParts br J x y).2 =
        -nijenhuis br J x y := by
  intro x y
  simp only [complexBracketParts, nijenhuis, hJ.1.1]
  abel

private lemma diff_nijenhuis_properties
    (V : Type) [AddCommGroup V] [Module ℝ V]
    (J : V → V) (hJ : IsAlmostComplex J) :
    (∀ u v : V, diffNijenhuis J (fun _ _ => 0) u v = 0) ∧
    (∀ (A Ainv : V → V), IsLinearEndo A → IsLinearEndo Ainv →
      (∀ v, A (Ainv v) = v) → (∀ v, Ainv (A v) = v) →
      IsAlmostComplex (fun v => A (J (Ainv v)))) := by
  refine ⟨?_, ?_⟩
  · intro u v
    simp only [diffNijenhuis, sub_self, endo_zero hJ.1]
  · intro A Ainv hA hAinv hAAinv hAinva
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x y
      simp only [hAinv.1, hJ.1.1, hA.1]
    · intro c x
      simp only [hAinv.2, hJ.1.2, hA.2]
    · intro x
      dsimp only
      rw [hAinva (J (Ainv x)), hJ.2, endo_neg hA, hAAinv x]

-- =========================================================================
-- Part 4: Critical C^1 vs C^{1,alpha} Schauder threshold
-- =========================================================================

private lemma schauder_threshold :
    (∀ (r : ℝ), 0 ≤ r → r < 1 →
      ∀ N : ℕ, schauderPartialSum r N ≤ 1 / (1 - r)) ∧
    (∀ M : ℝ, ∃ N : ℕ, M < schauderPartialSum 1 N) ∧
    (∀ (n : ℕ) (J : (Fin n → ℝ) → (Fin n → ℝ)),
      IsAlmostComplex J →
      (∀ u v : Fin n → ℝ, symmetrizedDot n J (J u) (J v) = symmetrizedDot n J u v) ∧
      (∀ u : Fin n → ℝ, symmetrizedDot n J u (J u) = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr0 hr1 N
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hgeom : (1 - r) * schauderPartialSum r N = 1 - r ^ N := by
      induction N with
      | zero => simp [schauderPartialSum]
      | succ N ih =>
        simp only [schauderPartialSum, Finset.sum_range_succ]
        rw [mul_add]
        change (1 - r) * schauderPartialSum r N + (1 - r) * r ^ N = 1 - r ^ (N + 1)
        rw [ih]
        calc 1 - r ^ N + (1 - r) * r ^ N
            = 1 - r ^ N + (r ^ N - r * r ^ N) := by rw [sub_mul, one_mul]
          _ = 1 - r ^ (N + 1) := by
            rw [pow_succ']
            abel
    have hpow : 0 ≤ r ^ N := pow_nonneg hr0 N
    have hle : (1 - r) * schauderPartialSum r N ≤ 1 := by
      rw [hgeom]
      exact sub_le_self 1 hpow
    exact (le_div_iff₀' h1r).mpr hle
  · intro M
    obtain ⟨N, hN⟩ := Archimedean.arch M zero_lt_one
    refine ⟨N + 1, ?_⟩
    have hsum : schauderPartialSum 1 (N + 1) = ((N + 1 : ℕ) : ℝ) := by
      simp only [schauderPartialSum, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
    rw [hsum]
    have hN' : M ≤ (N : ℝ) := by simpa only [nsmul_eq_mul, mul_one] using hN
    have hlt : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact lt_add_one (N : ℝ)
    exact lt_of_le_of_lt hN' hlt
  · intro n J hJ
    have hg := symmDot_properties n J hJ
    exact ⟨hg.2.2.2.2.2.1, hg.2.2.2.2.2.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_457905.main :=
  ⟨⟨ac_algebra, odd_no_almost_complex⟩, nijenhuis_identities,
    ⟨complex_involution_eq, diff_nijenhuis_properties⟩, schauder_threshold⟩
