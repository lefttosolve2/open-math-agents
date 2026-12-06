import OMAStatements.S_mo_59886
import Mathlib

/-!
# Disproof for mo-59886: Pairwise-independent counterexample to Talagrand concentration

Constructs a pairwise-independent (`k = 2`) probability distribution with uniform `{0,1}`-marginals
on the 15-dimensional hypercube using the 16 Hadamard codewords `enc v : Fin 15 → Bool` indexed
by `v : Fin 4 → Bool`. The linear 1-Lipschitz convex function `F(y) = (∑ i, y i) / √15` takes
value `0` on `enc 0` (probability `1/16`) and `8 / √15` on the other 15 codewords (probability
`15/16`). Thus `M = 8 / √15` is a median, while at `t = 2 < 8 / √15` we have
`Pr[|F(X) - M| > 2] = 1/16 > 2 * exp(-4)`.
-/

open OMA.S_mo_59886

private def enc (v : Fin 4 → Bool) (i : Fin 15) : Bool :=
  xor (xor (v 0 && (i.1 + 1).testBit 0) (v 1 && (i.1 + 1).testBit 1))
      (xor (v 2 && (i.1 + 1).testBit 2) (v 3 && (i.1 + 1).testBit 3))

private lemma and_xor_distrib_right' (a b c : Bool) :
    ((xor a b) && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma xor4 : ∀ a b c d e f g h : Bool,
    xor (xor (xor a e) (xor b f)) (xor (xor c g) (xor d h)) =
      xor (xor (xor a b) (xor c d)) (xor (xor e f) (xor g h)) := by
  decide

private lemma xor_xor_self : ∀ a b : Bool, xor (xor a b) b = a := by
  decide

private lemma enc_xor (v m : Fin 4 → Bool) (i : Fin 15) :
    enc (fun j => xor (v j) (m j)) i = xor (enc v i) (enc m i) := by
  simp only [enc, and_xor_distrib_right']
  exact xor4 _ _ _ _ _ _ _ _

private lemma enc_injective : Function.Injective enc :=
  by decide

private lemma enc_single_flip : ∀ i : Fin 15, ∃ m : Fin 4 → Bool, enc m i = true := by
  decide

private lemma enc_pair_flip :
    ∀ i j : Fin 15, i ≠ j → ∃ m : Fin 4 → Bool, enc m i = true ∧ enc m j = false := by
  decide

private lemma enc_weight_nonzero :
    ∀ v : Fin 4 → Bool, v ≠ (fun _ => false) →
      (Finset.univ.filter fun i : Fin 15 => enc v i = true).card = 8 := by
  decide

private lemma enc_zero : ∀ i : Fin 15, enc (fun _ => false) i = false := by
  decide

private lemma card_filter_eq_of_invol {α : Type} [Fintype α] [DecidableEq α]
    (p q : α → Bool) (σ : α → α) (hinv : ∀ x, σ (σ x) = x)
    (hpq : ∀ x, p (σ x) = q x) :
    (Finset.univ.filter (fun x => p x = true)).card =
      (Finset.univ.filter (fun x => q x = true)).card := by
  refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hq : q (σ x) = p x := by simpa [hinv x] using (hpq (σ x)).symm
    rw [hq, hx]
  · intro x _ y _ hxy
    simpa [hinv x, hinv y] using congrArg σ hxy
  · intro y hy
    refine ⟨σ y, ?_, hinv y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [hpq y, hy]

private lemma enc_card_single (i : Fin 15) (b : Bool) :
    (Finset.univ.filter fun v : Fin 4 → Bool => decide (enc v i = b)).card = 8 := by
  obtain ⟨m, hm⟩ := enc_single_flip i
  let σ : (Fin 4 → Bool) → (Fin 4 → Bool) := fun v t => xor (v t) (m t)
  have hinv : ∀ v, σ (σ v) = v := fun v => funext fun t => xor_xor_self (v t) (m t)
  have hswap :
      (Finset.univ.filter fun v : Fin 4 → Bool => decide (enc v i = true)).card =
        (Finset.univ.filter fun v : Fin 4 → Bool => decide (enc v i = false)).card := by
    refine card_filter_eq_of_invol _ _ σ hinv (fun v => ?_)
    have he : enc (σ v) i = !(enc v i) := by simpa [σ, hm] using enc_xor v m i
    rw [he]
    generalize enc v i = a
    cases a <;> rfl
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 4 → Bool))) (p := fun v => enc v i = true)
  have hT :
      (Finset.univ.filter fun v : Fin 4 → Bool => enc v i = true) =
        Finset.univ.filter fun v : Fin 4 → Bool => decide (enc v i = true) = true := by
    ext v; simp
  have hF :
      (Finset.univ.filter fun v : Fin 4 → Bool => ¬(enc v i = true)) =
        Finset.univ.filter fun v : Fin 4 → Bool => decide (enc v i = false) = true := by
    ext v; cases enc v i <;> simp
  have huniv : (Finset.univ : Finset (Fin 4 → Bool)).card = 16 := by decide
  rw [huniv, hT, hF] at hsplit
  cases b <;> omega

private lemma enc_card_pair (i j : Fin 15) (hij : i ≠ j) (b₁ b₂ : Bool) :
    (Finset.univ.filter fun v : Fin 4 → Bool => decide (enc v i = b₁ ∧ enc v j = b₂)).card = 4 := by
  obtain ⟨m₁, hm₁i, hm₁j⟩ := enc_pair_flip i j hij
  obtain ⟨m₂, hm₂j, hm₂i⟩ := enc_pair_flip j i hij.symm
  let σ₁ : (Fin 4 → Bool) → (Fin 4 → Bool) := fun v t => xor (v t) (m₁ t)
  let σ₂ : (Fin 4 → Bool) → (Fin 4 → Bool) := fun v t => xor (v t) (m₂ t)
  have hinv₁ : ∀ v, σ₁ (σ₁ v) = v := fun v => funext fun t => xor_xor_self (v t) (m₁ t)
  have hinv₂ : ∀ v, σ₂ (σ₂ v) = v := fun v => funext fun t => xor_xor_self (v t) (m₂ t)
  have h1 : ∀ b,
      (Finset.univ.filter fun v : Fin 4 → Bool => decide (enc v i = true ∧ enc v j = b)).card =
        (Finset.univ.filter fun v : Fin 4 → Bool => decide (enc v i = false ∧ enc v j = b)).card := by
    intro b
    refine card_filter_eq_of_invol _ _ σ₁ hinv₁ (fun v => ?_)
    have hei : enc (σ₁ v) i = !(enc v i) := by simpa [σ₁, hm₁i] using enc_xor v m₁ i
    have hej : enc (σ₁ v) j = enc v j := by simpa [σ₁, hm₁j] using enc_xor v m₁ j
    rw [hei, hej]
    generalize enc v i = a
    generalize enc v j = c
    cases a <;> cases c <;> cases b <;> rfl
  have h2 : ∀ b,
      (Finset.univ.filter fun v : Fin 4 → Bool => decide (enc v i = b ∧ enc v j = true)).card =
        (Finset.univ.filter fun v : Fin 4 → Bool => decide (enc v i = b ∧ enc v j = false)).card := by
    intro b
    refine card_filter_eq_of_invol _ _ σ₂ hinv₂ (fun v => ?_)
    have hei : enc (σ₂ v) i = enc v i := by simpa [σ₂, hm₂i] using enc_xor v m₂ i
    have hej : enc (σ₂ v) j = !(enc v j) := by simpa [σ₂, hm₂j] using enc_xor v m₂ j
    rw [hei, hej]
    generalize enc v i = a
    generalize enc v j = c
    cases a <;> cases c <;> cases b <;> rfl
  have hpartT := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun v : Fin 4 → Bool => enc v i = true))
    (p := fun v => enc v j = true)
  have hpartF := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun v : Fin 4 → Bool => enc v i = false))
    (p := fun v => enc v j = true)
  have hsT := enc_card_single i true
  have hsF := enc_card_single i false
  simp only [Finset.filter_filter] at hpartT hpartF
  have ht0 :
      (Finset.univ.filter fun v : Fin 4 → Bool => enc v i = true) =
        Finset.univ.filter fun v : Fin 4 → Bool => decide (enc v i = true) = true := by
    ext v; simp
  have hf0 :
      (Finset.univ.filter fun v : Fin 4 → Bool => enc v i = false) =
        Finset.univ.filter fun v : Fin 4 → Bool => decide (enc v i = false) = true := by
    ext v; simp
  have htT :
      (Finset.univ.filter fun v : Fin 4 → Bool => enc v i = true ∧ enc v j = true) =
        Finset.univ.filter fun v : Fin 4 → Bool => decide (enc v i = true ∧ enc v j = true) = true := by
    ext v; simp
  have htF :
      (Finset.univ.filter fun v : Fin 4 → Bool => enc v i = true ∧ ¬(enc v j = true)) =
        Finset.univ.filter fun v : Fin 4 → Bool => decide (enc v i = true ∧ enc v j = false) = true := by
    ext v; cases enc v j <;> simp
  have hfT :
      (Finset.univ.filter fun v : Fin 4 → Bool => enc v i = false ∧ enc v j = true) =
        Finset.univ.filter fun v : Fin 4 → Bool => decide (enc v i = false ∧ enc v j = true) = true := by
    ext v; simp
  have hfF :
      (Finset.univ.filter fun v : Fin 4 → Bool => enc v i = false ∧ ¬(enc v j = true)) =
        Finset.univ.filter fun v : Fin 4 → Bool => decide (enc v i = false ∧ enc v j = false) = true := by
    ext v; cases enc v j <;> simp
  rw [ht0, htT, htF] at hpartT
  rw [hf0, hfT, hfF] at hpartF
  have h1t := h1 true
  have h1f := h1 false
  have h2t := h2 true
  have h2f := h2 false
  cases b₁ <;> cases b₂ <;> omega

/-- Disproof of `OMA.S_mo_59886.main`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59886.main) := by
  classical
  intro hmain
  let supp : Finset (Fin 15 → Bool) := Finset.univ.image enc
  let w : (Fin 15 → Bool) → ℝ := fun x => if x ∈ supp then (1 / 16 : ℝ) else 0
  have hsum_prop : ∀ (P : (Fin 15 → Bool) → Prop) [DecidablePred P],
      (∑ x : Fin 15 → Bool, if P x then w x else 0) =
        ∑ v : Fin 4 → Bool, if P (enc v) then (1 / 16 : ℝ) else 0 := by
    intro P _
    have h1 : (∑ x : Fin 15 → Bool, if P x then w x else 0) =
        ∑ x ∈ supp, if P x then (1 / 16 : ℝ) else 0 := by
      calc
        ∑ x : Fin 15 → Bool, (if P x then (if x ∈ supp then (1 / 16 : ℝ) else 0) else 0)
            = ∑ x : Fin 15 → Bool, if x ∈ supp then (if P x then (1 / 16 : ℝ) else 0) else 0 := by
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hpx : P x <;> by_cases hxs : x ∈ supp <;> simp [hpx, hxs]
        _ = ∑ x ∈ supp, if P x then (1 / 16 : ℝ) else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, Finset.sum_image (fun v₁ _ v₂ _ hv => enc_injective hv)]
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x => by
    dsimp [w]; split_ifs <;> norm_num
  have hw_sum : ∑ x, w x = 1 := by
    have h := hsum_prop (fun _ => True)
    simp only [if_true] at h
    rw [h, Finset.sum_const]
    have hcard : (Finset.univ : Finset (Fin 4 → Bool)).card = 16 := by decide
    rw [hcard]
    norm_num
  have hsum_filter : ∀ (P : (Fin 4 → Bool) → Bool),
      (∑ v : Fin 4 → Bool, if P v = true then (1 / 16 : ℝ) else 0) =
        ((Finset.univ.filter fun v : Fin 4 → Bool => P v = true).card : ℝ) * (1 / 16 : ℝ) := by
    intro P
    have hfilt : (∑ v : Fin 4 → Bool, if P v = true then (1 / 16 : ℝ) else 0) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin 4 → Bool => P v = true), (1 / 16 : ℝ) := by
      rw [Finset.sum_filter]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  have hw_indep : ∀ (S : Finset (Fin 15)) (b : Fin 15 → Bool), S.card ≤ 2 →
      ∑ x, (if ∀ i ∈ S, x i = b i then w x else 0) =
        ∏ i ∈ S, ∑ x, (if x i = b i then w x else 0) := by
    intro S b hScard
    have hcard_cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hcard_cases with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0]
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, forall_const, ↓reduceIte,
        Finset.prod_empty, hw_sum]
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      simp only [Finset.mem_singleton, forall_eq, Finset.prod_singleton]
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
      rw [hsum_prop, Finset.prod_pair hij, hsum_prop, hsum_prop]
      have heqL : (fun v : Fin 4 → Bool =>
          if ∀ k ∈ ({i, j} : Finset (Fin 15)), enc v k = b k then (1 / 16 : ℝ) else 0) =
          fun v => if decide (enc v i = b i ∧ enc v j = b j) = true then (1 / 16 : ℝ) else 0 := by
        funext v
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
          decide_eq_true_eq]
      have heqR1 : (fun v : Fin 4 → Bool =>
          if enc v i = b i then (1 / 16 : ℝ) else 0) =
          fun v => if decide (enc v i = b i) = true then (1 / 16 : ℝ) else 0 := by
        funext v; simp only [decide_eq_true_eq]
      have heqR2 : (fun v : Fin 4 → Bool =>
          if enc v j = b j then (1 / 16 : ℝ) else 0) =
          fun v => if decide (enc v j = b j) = true then (1 / 16 : ℝ) else 0 := by
        funext v; simp only [decide_eq_true_eq]
      rw [heqL, hsum_filter, heqR1, hsum_filter, heqR2, hsum_filter]
      rw [enc_card_pair i j hij (b i) (b j), enc_card_single i (b i), enc_card_single j (b j)]
      norm_num
  let F : EuclideanSpace ℝ (Fin 15) → ℝ := fun y => (∑ i : Fin 15, y i) / Real.sqrt 15
  have hF_conv : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ => ?_⟩
    apply le_of_eq
    simp only [F, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  have hF_lip : LipschitzWith 1 F := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have hcs : (∑ i : Fin 15, (x i - y i)) ^ 2 ≤ 15 * ∑ i : Fin 15, (x i - y i) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 15)))
        (f := fun i => x i - y i)
    have hdist_sq : dist x y ^ 2 = ∑ i : Fin 15, (x i - y i) ^ 2 := by
      rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    have hF_diff : F x - F y = (∑ i : Fin 15, (x i - y i)) / Real.sqrt 15 := by
      simp only [F, ← sub_div, ← Finset.sum_sub_distrib]
    rw [hF_diff, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))]
    apply Real.sqrt_le_sqrt
    rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num), hdist_sq]
    linarith
  let v0 : Fin 4 → Bool := fun _ => false
  have hF_v0 : F (pt (enc v0)) = 0 := by
    have hpt0 : ∀ i : Fin 15, pt (enc v0) i = 0 := fun i => by
      simp [pt, v0, enc_zero i]
    simp [F, hpt0]
  have hF_nz : ∀ v : Fin 4 → Bool, v ≠ v0 → F (pt (enc v)) = 8 / Real.sqrt 15 := by
    intro v hv
    have hsum : ∑ i : Fin 15, pt (enc v) i = 8 := by
      have h1 : (∑ i : Fin 15, pt (enc v) i) =
          ∑ i : Fin 15, if enc v i = true then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [pt]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      norm_cast
      exact enc_weight_nonzero v hv
    simp [F, hsum]
  let M : ℝ := 8 / Real.sqrt 15
  have hsqrt_pos : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have hM_pos : 0 < M := div_pos (by norm_num) hsqrt_pos
  have hM1 : (1 / 2 : ℝ) ≤ ∑ x, (if F (pt x) ≤ M then w x else 0) := by
    rw [hsum_prop]
    have hall : ∀ v : Fin 4 → Bool, F (pt (enc v)) ≤ M := by
      intro v
      by_cases hv : v = v0
      · subst hv; rw [hF_v0]; exact le_of_lt hM_pos
      · rw [hF_nz v hv]
    have heq : (∑ v : Fin 4 → Bool, if F (pt (enc v)) ≤ M then (1 / 16 : ℝ) else 0) =
        ∑ _ : Fin 4 → Bool, (1 / 16 : ℝ) :=
      Finset.sum_congr rfl fun v _ => if_pos (hall v)
    rw [heq, Finset.sum_const]
    have hcard : (Finset.univ : Finset (Fin 4 → Bool)).card = 16 := by decide
    rw [hcard]
    norm_num
  have hM2 : (1 / 2 : ℝ) ≤ ∑ x, (if M ≤ F (pt x) then w x else 0) := by
    rw [hsum_prop]
    have heq : (∑ v : Fin 4 → Bool, if M ≤ F (pt (enc v)) then (1 / 16 : ℝ) else 0) =
        ∑ v : Fin 4 → Bool, if v ≠ v0 then (1 / 16 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v = v0
      · subst hv; simp [hF_v0, not_le.mpr hM_pos]
      · simp [hv, hF_nz v hv, M]
    rw [heq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun v : Fin 4 → Bool => v ≠ v0).card = 15 := by decide
    rw [hcard]
    norm_num
  have hconc := hmain 15 2 (by norm_num) w hw_nonneg hw_sum hw_indep F hF_conv hF_lip M hM1 hM2 2 (by norm_num)
  have hsqrt_lt4 : Real.sqrt 15 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2_lt_M : (2 : ℝ) < M := by
    rw [lt_div_iff₀ hsqrt_pos]
    linarith
  have htail : ∑ x, (if (2 : ℝ) < |F (pt x) - M| then w x else 0) = 1 / 16 := by
    rw [hsum_prop]
    have heq : (∑ v : Fin 4 → Bool, if (2 : ℝ) < |F (pt (enc v)) - M| then (1 / 16 : ℝ) else 0) =
        ∑ v : Fin 4 → Bool, if v = v0 then (1 / 16 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v = v0
      · subst hv
        rw [hF_v0, zero_sub, abs_neg, abs_of_pos hM_pos, if_pos h2_lt_M, if_pos rfl]
      · rw [hF_nz v hv, sub_self, abs_zero]
        have h2not : ¬((2 : ℝ) < 0) := by norm_num
        rw [if_neg h2not, if_neg hv]
    rw [heq, Finset.sum_ite_eq', if_pos (Finset.mem_univ v0)]
  rw [htail] at hconc
  have hexp1 : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp4 : (32 : ℝ) < Real.exp 4 := by
    have hpow : (5 / 2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have hexp_eq : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp_eq] at hpow
    linarith [show (32 : ℝ) < (5 / 2 : ℝ) ^ 4 by norm_num]
  have hexp_neg4 : 2 * Real.exp (-(2 ^ 2 : ℝ)) < 1 / 16 := by
    have hnorm : -(2 ^ 2 : ℝ) = -(4 : ℝ) := by norm_num
    rw [hnorm, Real.exp_neg, ← div_eq_mul_inv]
    rw [div_lt_iff₀ (Real.exp_pos 4)]
    linarith
  linarith
