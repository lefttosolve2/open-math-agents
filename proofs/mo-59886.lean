import OMAStatements.S_mo_59886

-- Disproof of MathOverflow 59886: the [7,3,4] simplex code on {0,1}^7 is 2-wise independent
-- and violates Talagrand's inequality for F(x) = ‖x‖, M = 2, t = 9/5.
-- Credit: @faddat

namespace OMA.Mo59886

open OMA.S_mo_59886 Finset

def codeword (a : Fin 8) (i : Fin 7) : Bool :=
  let m := i.val + 1
  xor (xor ((a.val % 2 == 1) && (m % 2 == 1))
           (((a.val / 2) % 2 == 1) && ((m / 2) % 2 == 1)))
      (((a.val / 4) % 2 == 1) && ((m / 4) % 2 == 1))

lemma codeword_inj : Function.Injective codeword := by
  intro a b h
  have h' : ∀ i : Fin 7, codeword a i = codeword b i := congrFun h
  revert a b h'
  decide

lemma codeword_weight (a : Fin 8) (ha : a ≠ 0) :
    (Finset.univ.filter (fun i : Fin 7 => codeword a i = true)).card = 4 := by
  revert a ha
  decide

lemma codeword_zero (i : Fin 7) : codeword 0 i = false := by
  revert i
  decide

lemma codeword_marginal (i : Fin 7) (v : Bool) :
    (Finset.univ.filter (fun a : Fin 8 => codeword a i = v)).card = 4 := by
  revert i v
  decide

lemma codeword_pair (i j : Fin 7) (hij : i ≠ j) (v₁ v₂ : Bool) :
    (Finset.univ.filter (fun a : Fin 8 => codeword a i = v₁ ∧ codeword a j = v₂)).card = 2 := by
  revert i j hij v₁ v₂
  decide

noncomputable def w (x : Fin 7 → Bool) : ℝ :=
  if ∃ a : Fin 8, codeword a = x then (1 / 8 : ℝ) else 0

lemma sum_w_filter (P : (Fin 7 → Bool) → Prop) [DecidablePred P] :
    (∑ x : Fin 7 → Bool, if P x then w x else 0) =
      ((Finset.univ.filter (fun a : Fin 8 => P (codeword a))).card : ℝ) * (1 / 8 : ℝ) := by
  classical
  have h1 : ∀ x : Fin 7 → Bool,
      (if P x then w x else 0) =
        if x ∈ (Finset.univ.image codeword).filter P then (1 / 8 : ℝ) else 0 := by
    intro x
    simp only [w, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    by_cases hP : P x
    · by_cases hC : ∃ a : Fin 8, codeword a = x
      · simp [hP, hC]
      · simp [hP, hC]
    · simp [hP]
  simp_rw [h1]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have himg : (Finset.univ.image codeword).filter P =
      (Finset.univ.filter (fun a : Fin 8 => P (codeword a))).image codeword := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, rfl⟩, hP⟩
      exact ⟨a, hP, rfl⟩
    · rintro ⟨a, hP, rfl⟩
      exact ⟨⟨a, rfl⟩, hP⟩
  rw [himg, Finset.card_image_of_injective _ codeword_inj]

lemma norm_pt_codeword (a : Fin 8) :
    ‖pt (codeword a)‖ = if a = 0 then (0 : ℝ) else 2 := by
  rw [EuclideanSpace.norm_eq]
  by_cases ha : a = 0
  · subst ha
    simp [pt, codeword_zero]
  · rw [if_neg ha]
    have hsum : (∑ i : Fin 7, ‖(pt (codeword a)) i‖ ^ 2) = 4 := by
      have hterm : ∀ i : Fin 7, ‖(pt (codeword a)) i‖ ^ 2 =
          if codeword a i = true then (1 : ℝ) else 0 := by
        intro i
        simp only [pt, WithLp.ofLp_toLp]
        cases codeword a i <;> simp
      simp_rw [hterm]
      rw [Finset.sum_boole]
      exact_mod_cast codeword_weight a ha
    rw [hsum]
    norm_num

end OMA.Mo59886

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59886.main) := by
  classical
  intro h
  have hw_nonneg : ∀ x, 0 ≤ OMA.Mo59886.w x := by
    intro x
    unfold OMA.Mo59886.w
    split_ifs <;> norm_num
  have hw_sum : ∑ x : Fin 7 → Bool, OMA.Mo59886.w x = 1 := by
    have h1 := OMA.Mo59886.sum_w_filter (fun _ => True)
    simp only [ite_true, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h1
    rw [h1]
    norm_num
  have hw_indep : ∀ (S : Finset (Fin 7)) (b : Fin 7 → Bool), S.card ≤ 2 →
      ∑ x, (if ∀ i ∈ S, x i = b i then OMA.Mo59886.w x else 0) =
        ∏ i ∈ S, ∑ x, (if x i = b i then OMA.Mo59886.w x else 0) := by
    intro S b hS
    have hmarg : ∀ i : Fin 7,
        (∑ x, if x i = b i then OMA.Mo59886.w x else 0) = (1 / 2 : ℝ) := by
      intro i
      rw [OMA.Mo59886.sum_w_filter (fun x => x i = b i), OMA.Mo59886.codeword_marginal i (b i)]
      norm_num
    have hrhs : (∏ i ∈ S, ∑ x, if x i = b i then OMA.Mo59886.w x else 0) =
        (1 / 2 : ℝ) ^ S.card := by
      rw [Finset.prod_congr rfl (fun i _ => hmarg i), Finset.prod_const]
    rw [hrhs, OMA.Mo59886.sum_w_filter (fun x => ∀ i ∈ S, x i = b i)]
    interval_cases hc : S.card
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp hc
      subst hS0
      simp
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
      simp only [Finset.mem_singleton, forall_eq, OMA.Mo59886.codeword_marginal]
      norm_num
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        OMA.Mo59886.codeword_pair i j hij]
      norm_num
  have hF_conv : ConvexOn ℝ Set.univ (fun v : EuclideanSpace ℝ (Fin 7) => ‖v‖) :=
    convexOn_univ_norm
  have hF_lip : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin 7) => ‖v‖) :=
    lipschitzWith_one_norm
  have hmed_le : (1 / 2 : ℝ) ≤ ∑ x, if ‖OMA.S_mo_59886.pt x‖ ≤ (2 : ℝ) then OMA.Mo59886.w x else 0 := by
    rw [OMA.Mo59886.sum_w_filter (fun x => ‖OMA.S_mo_59886.pt x‖ ≤ 2)]
    have hall : Finset.univ.filter (fun a : Fin 8 => ‖OMA.S_mo_59886.pt (OMA.Mo59886.codeword a)‖ ≤ 2) =
        Finset.univ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        OMA.Mo59886.norm_pt_codeword]
      split_ifs <;> norm_num
    rw [hall, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hmed_ge : (1 / 2 : ℝ) ≤ ∑ x, if (2 : ℝ) ≤ ‖OMA.S_mo_59886.pt x‖ then OMA.Mo59886.w x else 0 := by
    rw [OMA.Mo59886.sum_w_filter (fun x => (2 : ℝ) ≤ ‖OMA.S_mo_59886.pt x‖)]
    have hnz : Finset.univ.filter (fun a : Fin 8 => (2 : ℝ) ≤ ‖OMA.S_mo_59886.pt (OMA.Mo59886.codeword a)‖) =
        Finset.univ.erase 0 := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
        OMA.Mo59886.norm_pt_codeword]
      by_cases ha : a = 0 <;> simp [ha]
    rw [hnz, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
    norm_num
  have hspec := h 7 2 le_rfl OMA.Mo59886.w hw_nonneg hw_sum hw_indep
    (fun v => ‖v‖) hF_conv hF_lip 2 hmed_le hmed_ge (9 / 5 : ℝ) (by norm_num)
  have hlhs : (1 / 8 : ℝ) ≤
      ∑ x, if (9 / 5 : ℝ) < |‖OMA.S_mo_59886.pt x‖ - 2| then OMA.Mo59886.w x else 0 := by
    rw [OMA.Mo59886.sum_w_filter (fun x => (9 / 5 : ℝ) < |‖OMA.S_mo_59886.pt x‖ - 2|)]
    have h0 : (0 : Fin 8) ∈
        Finset.univ.filter (fun a : Fin 8 =>
          (9 / 5 : ℝ) < |‖OMA.S_mo_59886.pt (OMA.Mo59886.codeword a)‖ - 2|) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, OMA.Mo59886.norm_pt_codeword, ite_true]
      norm_num
    have hcard : 1 ≤ (Finset.univ.filter (fun a : Fin 8 =>
        (9 / 5 : ℝ) < |‖OMA.S_mo_59886.pt (OMA.Mo59886.codeword a)‖ - 2|)).card :=
      Finset.one_le_card.mpr ⟨0, h0⟩
    have hcardR : (1 : ℝ) ≤ ((Finset.univ.filter (fun a : Fin 8 =>
        (9 / 5 : ℝ) < |‖OMA.S_mo_59886.pt (OMA.Mo59886.codeword a)‖ - 2|)).card : ℝ) := by
      exact_mod_cast hcard
    linarith
  have hrhs : 2 * Real.exp (-((9 / 5 : ℝ) ^ 2)) < (1 / 8 : ℝ) := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he3 : (16 : ℝ) < Real.exp 3 := by
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h3]
      have hpow : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      linarith
    have hlt : Real.exp (-((9 / 5 : ℝ) ^ 2)) < Real.exp (-3) :=
      Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_neg 3] at hlt
    have hinv : (Real.exp 3)⁻¹ < (1 / 16 : ℝ) := by
      rw [inv_lt_comm₀ (Real.exp_pos 3) (by norm_num)]
      linarith
    linarith
  linarith
