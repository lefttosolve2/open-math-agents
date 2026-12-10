import OMAStatements.S_mo_480048
import Mathlib

-- Problem: mo-480048
-- Upstream: https://mathoverflow.net/questions/480048
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux480048

open CategoryTheory CategoryTheory.Limits OMA.S_mo_480048

theorem isZeroS : IsZero Obj.singleton := by
  refine ⟨fun Y => ⟨⟨⟨⟨fun _ => 0, rfl⟩⟩, fun f => ?_⟩⟩, fun Y => ⟨⟨⟨⟨fun _ => 0, rfl⟩⟩, fun f => ?_⟩⟩⟩
  · apply Subtype.ext
    funext t
    have ht : t = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [ht]
    exact f.property
  · apply Subtype.ext
    funext t
    exact Subsingleton.elim (α := Fin 1) _ _

theorem fin2 : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide

theorem id_ne_zero : (𝟙 (Obj.pair : Obj)) ≠ 0 := by
  intro h
  have h2 := congrArg (fun g : (Obj.pair : Obj) ⟶ Obj.pair => g.val (1 : Fin 2)) h
  exact absurd h2 (by decide : ¬ ((1 : Fin 2) = 0))

theorem pair_cases (f : (Obj.pair : Obj) ⟶ Obj.pair) : f = 0 ∨ f = 𝟙 _ := by
  rcases fin2 (f.val (1 : Fin 2)) with h | h
  · left
    apply Subtype.ext
    funext t
    rcases fin2 t with rfl | rfl
    · exact f.property
    · exact h
  · right
    apply Subtype.ext
    funext t
    rcases fin2 t with rfl | rfl
    · exact f.property
    · exact h

theorem chain_le (D : Type) [Category D] [Fintype D]
    [∀ X Y : D, Fintype (X ⟶ Y)] (M : ℕ) (hM : ∀ X Y : D, Fintype.card (X ⟶ Y) ≤ M) (m : ℕ) :
    chainCount D m ≤ (Fintype.card D) ^ (m + 1) * M ^ m := by
  unfold chainCount
  calc _ ≤ ∑ _X : Fin (m + 1) → D, M ^ m := Finset.sum_le_sum (fun X _ => by
        calc ∏ j : Fin m, Fintype.card (X j.castSucc ⟶ X j.succ) ≤ ∏ _j : Fin m, M :=
              Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun j _ => hM _ _)
          _ = M ^ m := by simp)
    _ = _ := by simp

theorem exp_third : Real.exp (1 / 3) < 2 := by
  have h := Real.add_one_le_exp (-(1 / 3 : ℝ))
  rw [Real.exp_neg] at h
  have hpos := Real.exp_pos (1 / 3 : ℝ)
  have : (2 / 3 : ℝ) * Real.exp (1 / 3) ≤ 1 := by
    calc (2 / 3 : ℝ) * Real.exp (1 / 3) ≤ (Real.exp (1 / 3))⁻¹ * Real.exp (1 / 3) := by
          apply mul_le_mul_of_nonneg_right _ hpos.le
          linarith
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  linarith

theorem last (h3 : Fintype.card ((Obj.pair : Obj) ⟶ Obj.pair) = 2)
    (D : Type) [Category D] [Fintype D] [∀ X Y : D, Fintype (X ⟶ Y)] :
    ∃ s : ℝ, 0 < s ∧ Summable (noguchiTerms D s) ∧ eulerFactor s ≠ noguchi D s := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ X Y : D, Fintype.card (X ⟶ Y) ≤ M :=
    ⟨∑ p : D × D, Fintype.card (p.1 ⟶ p.2), fun X Y =>
      Finset.single_le_sum (f := fun p : D × D => Fintype.card (p.1 ⟶ p.2))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (X, Y))⟩
  set N := Fintype.card D with hN
  set R : ℕ := (N + 1) * (M + 1) with hR
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by
    have : 1 ≤ R := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    exact_mod_cast this
  have hRpos : (0 : ℝ) < R := by linarith
  set s : ℝ := 1 / (4 * (R : ℝ) ^ 2) with hs
  have hspos : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]
    nlinarith
  have hRs : (R : ℝ) ^ 2 * s = 1 / 4 := by
    rw [hs]; field_simp
  have hchain : ∀ m, (chainCount D (m + 1) : ℝ) ≤ (R : ℝ) ^ (m + 2) := by
    intro m
    have h1 := chain_le D M hM (m + 1)
    have h2 : N ^ (m + 1 + 1) * M ^ (m + 1) ≤ R ^ (m + 2) := by
      calc N ^ (m + 1 + 1) * M ^ (m + 1) ≤ (N + 1) ^ (m + 2) * (M + 1) ^ (m + 2) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ _) _)
              ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
                (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)))
        _ = R ^ (m + 2) := by rw [hR, Nat.mul_pow]
    exact_mod_cast h1.trans h2
  have hnonneg : ∀ m, 0 ≤ noguchiTerms D s m := by
    intro m
    unfold noguchiTerms
    positivity
  have hle : ∀ m, noguchiTerms D s m ≤ 1 / 4 * (1 / 4 : ℝ) ^ m := by
    intro m
    unfold noguchiTerms
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hspow : 0 ≤ s ^ (m + 1) := by positivity
    calc (chainCount D (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) * s ^ (m + 1)
        ≤ (chainCount D (m + 1) : ℝ) * s ^ (m + 1) := by
          apply mul_le_mul_of_nonneg_right _ hspow
          exact div_le_self (Nat.cast_nonneg _) hm1
      _ ≤ (R : ℝ) ^ (m + 2) * s ^ (m + 1) := mul_le_mul_of_nonneg_right (hchain m) hspow
      _ ≤ ((R : ℝ) ^ 2) ^ (m + 1) * s ^ (m + 1) := by
          apply mul_le_mul_of_nonneg_right _ hspow
          rw [← pow_mul]
          exact pow_le_pow_right₀ hR1 (by omega)
      _ = (1 / 4 : ℝ) ^ (m + 1) := by rw [← mul_pow, hRs]
      _ = 1 / 4 * (1 / 4 : ℝ) ^ m := by rw [pow_succ']
  have hgeo : Summable (fun m : ℕ => 1 / 4 * (1 / 4 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum : Summable (noguchiTerms D s) := Summable.of_nonneg_of_le hnonneg hle hgeo
  refine ⟨s, hspos, hsum, ?_⟩
  have htsum : ∑' m, noguchiTerms D s m ≤ 1 / 3 := by
    calc ∑' m, noguchiTerms D s m ≤ ∑' m : ℕ, 1 / 4 * (1 / 4 : ℝ) ^ m :=
          hsum.tsum_le_tsum hle hgeo
      _ = 1 / 3 := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
  have hnog : noguchi D s < 2 := by
    unfold noguchi
    exact lt_of_le_of_lt (Real.exp_le_exp.2 htsum) exp_third
  have heul : 2 ≤ eulerFactor s := by
    unfold eulerFactor
    rw [h3]
    have ha : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [ha]
    have hx1 : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hx2 : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-s) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at hx2
    rw [le_inv_comm₀ (by norm_num) (by linarith)]
    linarith
  exact ne_of_gt (lt_of_lt_of_le hnog heul)

end OMA.Aux480048

open CategoryTheory CategoryTheory.Limits OMA.S_mo_480048 OMA.Aux480048 in
theorem OMA.solution : type_of% @OMA.S_mo_480048.main := by
  have h3 : Fintype.card ((Obj.pair : Obj) ⟶ Obj.pair) = 2 := by decide
  refine ⟨isZeroS, ?_, h3, ?_, fun D _ _ _ => last h3 D⟩
  · intro X
    constructor
    · intro hS
      cases X
      · exfalso
        have h := (hS.mono_isIso_iff_nonzero (𝟙 Obj.singleton)).1 inferInstance
        exact h (isZeroS.eq_of_src _ _)
      · rfl
    · rintro rfl
      refine ⟨fun {Y} f _ => ?_⟩
      have key : ∀ g : Y ⟶ Obj.pair, g = 0 → (IsIso g ↔ g ≠ 0) := by
        intro g hg
        constructor
        · intro hi
          exfalso
          have h1 := IsIso.inv_hom_id g
          have h2 : inv g ≫ g = 0 := (congrArg (fun k => inv g ≫ k) hg).trans comp_zero
          exact id_ne_zero (h1.symm.trans h2)
        · intro h; exact absurd hg h
      cases Y
      · exact key f (isZeroS.eq_of_src _ _)
      · rcases pair_cases f with h | h
        · exact key f h
        · subst h
          exact ⟨fun _ => id_ne_zero, fun _ => inferInstance⟩
  · apply Functor.IsLocalization.for_id
    intro X Y f hf
    cases X
    · cases Y
      · have : f = 𝟙 _ := isZeroS.eq_of_src _ _
        subst this
        exact (inferInstance : IsIso (𝟙 Obj.singleton))
      · exact absurd rfl hf.2
    · exact absurd rfl hf.1
