import OMAStatements.S_mo_249277

open Matrix

private abbrev SL2R : Type := SpecialLinearGroup (Fin 2) ℝ

private lemma sl2r_ext {A B : SL2R}
    (h : ∀ i j : Fin 2, (A : Matrix (Fin 2) (Fin 2) ℝ) i j = (B : Matrix (Fin 2) (Fin 2) ℝ) i j) :
    A = B :=
  Subtype.ext (Matrix.ext h)

private lemma sl2r_coe_mul (A B : SL2R) :
    ((A * B : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) =
      (A : Matrix (Fin 2) (Fin 2) ℝ) * (B : Matrix (Fin 2) (Fin 2) ℝ) :=
  rfl

private lemma sl2r_coe_one :
    ((1 : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
  rfl

private noncomputable def negI : SL2R :=
  ⟨!![-1, 0; 0, -1], by simp⟩

private lemma negI_ne_one : negI ≠ (1 : SL2R) := by
  intro h
  have h00 : (negI : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = ((1 : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 :=
    congrArg (fun M : SL2R => (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
  norm_num [negI] at h00

private lemma mem_carrier_mk_iff {G : Type} [Group G] (a b : G) :
    b ∈ (ConjClasses.mk a).carrier ↔ ∃ c : G, c * a * c⁻¹ = b := by
  rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]

private lemma negI_comm (A : SL2R) : A * negI = negI * A := by
  apply sl2r_ext
  intro i j
  rw [sl2r_coe_mul, sl2r_coe_mul]
  fin_cases i <;> fin_cases j <;> simp [negI, Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def diagSL (t : ℝ) (ht : t ≠ 0) : SL2R :=
  ⟨!![t, 0; 0, t⁻¹], by simp [ht]⟩

private lemma diagSL_inv (t : ℝ) (ht : t ≠ 0) :
    (diagSL t ht)⁻¹ = diagSL t⁻¹ (inv_ne_zero ht) := by
  apply inv_eq_of_mul_eq_one_right
  apply sl2r_ext
  intro i j
  rw [sl2r_coe_mul, sl2r_coe_one]
  fin_cases i <;> fin_cases j <;> simp [diagSL, Matrix.mul_apply, Fin.sum_univ_two, ht]

private lemma diagSL_conj_01 (A : SL2R) (t : ℝ) (ht : t ≠ 0) :
    ((diagSL t ht * A * (diagSL t ht)⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      t ^ 2 * (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by
  rw [diagSL_inv, sl2r_coe_mul, sl2r_coe_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, diagSL,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, inv_inv]
  ring

private lemma diagSL_conj_10 (A : SL2R) (t : ℝ) (ht : t ≠ 0) :
    ((diagSL t ht * A * (diagSL t ht)⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      (t⁻¹) ^ 2 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by
  rw [diagSL_inv, sl2r_coe_mul, sl2r_coe_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, diagSL,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, inv_inv]
  ring

private def shearU (t : ℝ) : SL2R :=
  ⟨!![1, t; 0, 1], by simp⟩

private def shearL (t : ℝ) : SL2R :=
  ⟨!![1, 0; t, 1], by simp⟩

private lemma shearU_add (s t : ℝ) : shearU (s + t) = shearU s * shearU t := by
  apply sl2r_ext
  intro i j
  rw [sl2r_coe_mul]
  fin_cases i <;> fin_cases j <;> simp [shearU, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma shearL_add (s t : ℝ) : shearL (s + t) = shearL s * shearL t := by
  apply sl2r_ext
  intro i j
  rw [sl2r_coe_mul]
  fin_cases i <;> fin_cases j <;> simp [shearL, Matrix.mul_apply, Fin.sum_univ_two]

private lemma shearU_inv (t : ℝ) : (shearU t)⁻¹ = shearU (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← shearU_add, add_neg_cancel]
  apply sl2r_ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [shearU]

private lemma shearU_diag_conj_01 (A : SL2R)
    (h01 : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0)
    (h10 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0) (t : ℝ) :
    ((shearU t * A * (shearU t)⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      t * ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 - (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0) := by
  rw [shearU_inv, sl2r_coe_mul, sl2r_coe_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, shearU,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h01, h10]
  ring

private lemma shearU_pow (t : ℝ) (m : ℕ) : (shearU t) ^ m = shearU ((m : ℝ) * t) := by
  induction m with
  | zero =>
      apply sl2r_ext
      intro i j
      rw [pow_zero, sl2r_coe_one]
      fin_cases i <;> fin_cases j <;> simp [shearU]
  | succ m ih =>
      rw [pow_succ, ih, ← shearU_add]
      congr 1
      push_cast
      ring

private lemma shearL_pow (t : ℝ) (m : ℕ) : (shearL t) ^ m = shearL ((m : ℝ) * t) := by
  induction m with
  | zero =>
      apply sl2r_ext
      intro i j
      rw [pow_zero, sl2r_coe_one]
      fin_cases i <;> fin_cases j <;> simp [shearL]
  | succ m ih =>
      rw [pow_succ, ih, ← shearL_add]
      congr 1
      push_cast
      ring

private lemma negI_from_shears :
    (shearU 1 * shearL (-1) * shearU 1) ^ 2 = negI := by
  apply sl2r_ext
  intro i j
  rw [sq, sl2r_coe_mul, sl2r_coe_mul, sl2r_coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [shearU, shearL, negI, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl2r_finite_conjClasses :
    {c : ConjClasses SL2R | c.carrier.Finite}.Finite := by
  have hsub : {c : ConjClasses SL2R | c.carrier.Finite} ⊆ {ConjClasses.mk negI, 1} := by
    intro c hc
    obtain ⟨A, rfl⟩ := ConjClasses.exists_rep c
    by_cases h1 : A = 1
    · right; simp [h1]; rfl
    · by_cases h2 : A = negI
      · left; simp [h2]
      · exfalso
        change Set.Finite (ConjClasses.mk A).carrier at hc
        have mem_conj : ∀ B : SL2R, B * A * B⁻¹ ∈ (ConjClasses.mk A).carrier := by
          intro B
          rw [mem_carrier_mk_iff]
          exact ⟨B, rfl⟩
        by_cases hb : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ≠ 0
        · let f : ℕ → SL2R := fun n =>
            let D := diagSL ((n : ℝ) + 1) (by positivity)
            D * A * D⁻¹
          have hf_inj : Function.Injective f := by
            intro m n hmn
            have h01 := congrArg (fun M : SL2R => (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1) hmn
            simp only [f] at h01
            rw [diagSL_conj_01, diagSL_conj_01] at h01
            have hsq : ((m : ℝ) + 1) ^ 2 = ((n : ℝ) + 1) ^ 2 := mul_right_cancel₀ hb h01
            have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
            have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have heq : (m : ℝ) + 1 = (n : ℝ) + 1 := by nlinarith
            exact Nat.cast_injective (add_right_cancel heq)
          have hinf : (ConjClasses.mk A).carrier.Infinite :=
            Set.infinite_of_injective_forall_mem hf_inj (fun n => mem_conj _)
          exact hinf hc
        · push Not at hb
          by_cases hc10 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0
          · let f : ℕ → SL2R := fun n =>
              let D := diagSL ((n : ℝ) + 1) (by positivity)
              D * A * D⁻¹
            have hf_inj : Function.Injective f := by
              intro m n hmn
              have h10 := congrArg (fun M : SL2R => (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0) hmn
              simp only [f] at h10
              rw [diagSL_conj_10, diagSL_conj_10] at h10
              have hsq : ((m : ℝ) + 1)⁻¹ ^ 2 = ((n : ℝ) + 1)⁻¹ ^ 2 :=
                mul_right_cancel₀ hc10 h10
              have hsq' : ((m : ℝ) + 1) ^ 2 = ((n : ℝ) + 1) ^ 2 := by
                exact inv_inj.mp (by simpa [inv_pow] using hsq)
              have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
              have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
              have heq : (m : ℝ) + 1 = (n : ℝ) + 1 := by nlinarith
              exact Nat.cast_injective (add_right_cancel heq)
            have hinf : (ConjClasses.mk A).carrier.Infinite :=
              Set.infinite_of_injective_forall_mem hf_inj (fun n => mem_conj _)
            exact hinf hc
          · push Not at hc10
            have hdet : (A : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := A.prop
            rw [Matrix.det_fin_two] at hdet
            simp only [hb, hc10, mul_zero, sub_zero] at hdet
            set a : ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0
            set d : ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1
            have had_ne : d - a ≠ 0 := by
              intro hda
              have haeq : a = d := (sub_eq_zero.mp hda).symm
              rw [← haeq] at hdet
              have hsq : a ^ 2 = 1 := by linarith
              rcases sq_eq_one_iff.mp hsq with hpos | hneg
              · apply h1
                apply sl2r_ext
                intro i j
                fin_cases i <;> fin_cases j <;> simp [a, d, ← haeq, hpos, hb, hc10]
              · apply h2
                apply sl2r_ext
                intro i j
                fin_cases i <;> fin_cases j <;> simp [negI, a, d, ← haeq, hneg, hb, hc10]
            let f : ℕ → SL2R := fun n => shearU (n : ℝ) * A * (shearU (n : ℝ))⁻¹
            have hf_inj : Function.Injective f := by
              intro m n hmn
              have h01 := congrArg (fun M : SL2R => (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1) hmn
              simp only [f] at h01
              rw [shearU_diag_conj_01 A hb hc10, shearU_diag_conj_01 A hb hc10] at h01
              exact Nat.cast_injective (mul_right_cancel₀ had_ne h01)
            have hinf : (ConjClasses.mk A).carrier.Infinite :=
              Set.infinite_of_injective_forall_mem hf_inj (fun n => mem_conj _)
            exact hinf hc
  exact (Set.Finite.insert (ConjClasses.mk negI) (Set.finite_singleton (1 : ConjClasses SL2R))).subset hsub

theorem OMA.solution : type_of% @OMA.S_mo_249277.main := by
  intro hall
  obtain ⟨H, hH, hconj⟩ := hall SL2R sl2r_finite_conjClasses
  let _ : H.FiniteIndex := hH
  have : Finite (SL2R ⧸ H) := inferInstance
  letI : Fintype (SL2R ⧸ H) := Fintype.ofFinite (SL2R ⧸ H)
  let M : ℕ := Fintype.card (SL2R ⧸ H)
  let N : ℕ := M.factorial
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  have pow_mem_N : ∀ g : SL2R, g ^ N ∈ H := by
    intro g
    have hcard : Fintype.card (SL2R ⧸ H) < Fintype.card (Fin (M + 1)) := by
      simp [M]
    obtain ⟨i, j, hne, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt
        (fun k : Fin (M + 1) => ((g ^ k.val : SL2R) : SL2R ⧸ H)) hcard
    have hij_cases : i.val < j.val ∨ j.val < i.val :=
      lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have hex_d : ∃ d : ℕ, 0 < d ∧ d ≤ M ∧ g ^ d ∈ H := by
      rcases hij_cases with hij | hji
      · refine ⟨j.val - i.val, Nat.sub_pos_of_lt hij, by omega, ?_⟩
        have hq : ((g ^ i.val : SL2R) : SL2R ⧸ H) = ((g ^ j.val : SL2R) : SL2R ⧸ H) := heq
        rw [QuotientGroup.eq] at hq
        have hp : (g ^ i.val)⁻¹ * g ^ j.val = g ^ (j.val - i.val) := by
          have hsum : i.val + (j.val - i.val) = j.val := Nat.add_sub_cancel' hij.le
          conv_lhs => rw [← hsum, pow_add, ← mul_assoc, inv_mul_cancel, one_mul]
        rwa [hp] at hq
      · refine ⟨i.val - j.val, Nat.sub_pos_of_lt hji, by omega, ?_⟩
        have hq : ((g ^ j.val : SL2R) : SL2R ⧸ H) = ((g ^ i.val : SL2R) : SL2R ⧸ H) := heq.symm
        rw [QuotientGroup.eq] at hq
        have hp : (g ^ j.val)⁻¹ * g ^ i.val = g ^ (i.val - j.val) := by
          have hsum : j.val + (i.val - j.val) = i.val := Nat.add_sub_cancel' hji.le
          conv_lhs => rw [← hsum, pow_add, ← mul_assoc, inv_mul_cancel, one_mul]
        rwa [hp] at hq
    obtain ⟨d, hd_pos, hd_le, hd_mem⟩ := hex_d
    have hd_dvd : d ∣ N := Nat.dvd_factorial hd_pos hd_le
    obtain ⟨q, hq⟩ := hd_dvd
    rw [hq, pow_mul]
    exact H.pow_mem hd_mem q
  have hU : shearU 1 ∈ H := by
    have heq : (shearU (1 / (N : ℝ))) ^ N = shearU 1 := by
      rw [shearU_pow, mul_one_div_cancel hN_ne]
    rw [← heq]
    exact pow_mem_N _
  have hL : shearL (-1) ∈ H := by
    have heq : (shearL (-1 / (N : ℝ))) ^ N = shearL (-1) := by
      rw [shearL_pow, mul_div_cancel₀ _ hN_ne]
    rw [← heq]
    exact pow_mem_N _
  have hneg : negI ∈ H := by
    rw [← negI_from_shears]
    exact H.pow_mem (H.mul_mem (H.mul_mem hU hL) hU) 2
  let x : H := ⟨negI, hneg⟩
  have hx_cent : ∀ y : H, y * x * y⁻¹ = x := by
    intro y
    apply Subtype.ext
    change (y : SL2R) * negI * (y : SL2R)⁻¹ = negI
    rw [negI_comm, mul_assoc, mul_inv_cancel, mul_one]
  have hfin : (ConjClasses.mk x).carrier.Finite := by
    have hsub : (ConjClasses.mk x).carrier ⊆ {x} := by
      intro z hz
      rw [mem_carrier_mk_iff] at hz
      obtain ⟨y, hy⟩ := hz
      rw [hx_cent y] at hy
      exact hy.symm
    exact (Set.finite_singleton x).subset hsub
  have hc1 := hconj (ConjClasses.mk x) hfin
  have hx1 : x ∈ (1 : ConjClasses H).carrier := by
    rw [← hc1]
    exact ConjClasses.mem_carrier_mk
  change x ∈ (ConjClasses.mk (1 : H)).carrier at hx1
  rw [mem_carrier_mk_iff] at hx1
  obtain ⟨y, hy⟩ := hx1
  simp only [mul_one, mul_inv_cancel] at hy
  exact negI_ne_one (congrArg Subtype.val hy.symm)
