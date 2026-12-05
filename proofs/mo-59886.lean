import OMAStatements.S_mo_59886
open OMA.S_mo_59886
namespace OMAAux_S_mo_59886

open Classical in
theorem main_aux : ¬ (∀ (n k : ℕ), 2 ≤ k →
    ∀ (w : (Fin n → Bool) → ℝ),
      (∀ x, 0 ≤ w x) → ∑ x, w x = 1 →
      (∀ (S : Finset (Fin n)) (b : Fin n → Bool), S.card ≤ k →
        ∑ x, (if ∀ i ∈ S, x i = b i then w x else 0) =
          ∏ i ∈ S, ∑ x, (if x i = b i then w x else 0)) →
      ∀ (F : EuclideanSpace ℝ (Fin n) → ℝ),
        ConvexOn ℝ Set.univ F → LipschitzWith 1 F →
        ∀ (M : ℝ),
          (1 / 2 : ℝ) ≤ ∑ x, (if F (pt x) ≤ M then w x else 0) →
          (1 / 2 : ℝ) ≤ ∑ x, (if M ≤ F (pt x) then w x else 0) →
          ∀ t : ℝ, 0 ≤ t →
            ∑ x, (if t < |F (pt x) - M| then w x else 0) ≤ 2 * Real.exp (-(t ^ 2))) := by
  intro h
  obtain ⟨c, hc⟩ : ∃ c : Fin 8 → Fin 7 → Bool, c = ![
      ![false,false,false,false,false,false,false],
      ![true,false,true,false,true,false,true],
      ![false,true,true,false,false,true,true],
      ![true,true,false,false,true,true,false],
      ![false,false,false,true,true,true,true],
      ![true,false,true,true,false,true,false],
      ![false,true,true,true,true,false,false],
      ![true,true,false,true,false,false,true]] := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : (Fin 7 → Bool) → ℝ, ∀ x, w x = ∑ j : Fin 8, if c j = x then (1/8 : ℝ) else 0 :=
    ⟨_, fun _ => rfl⟩
  classical
  have hsum : ∀ (P : (Fin 7 → Bool) → Prop) [DecidablePred P],
      (∑ x, if P x then w x else 0) = ((Finset.univ.filter (fun j => P (c j))).card : ℝ) / 8 := by
    intro P _
    have h1 : ∀ x, (if P x then w x else 0) = ∑ j : Fin 8, if c j = x then (if P (c j) then (1/8 : ℝ) else 0) else 0 := by
      intro x
      by_cases hx : P x
      · rw [if_pos hx, hw]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases e : c j = x
        · rw [if_pos e, if_pos e, if_pos (e ▸ hx)]
        · rw [if_neg e, if_neg e]
      · rw [if_neg hx]
        refine (Finset.sum_eq_zero (fun j _ => ?_)).symm
        by_cases e : c j = x
        · rw [if_pos e, if_neg (e ▸ hx)]
        · rw [if_neg e]
    rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  have hone : ∀ (i : Fin 7) (u : Bool), (Finset.univ.filter (fun j => c j i = u)).card = 4 := by
    rw [hc]; decide
  have htwo : ∀ (i k : Fin 7), i ≠ k → ∀ u v : Bool, (Finset.univ.filter (fun j => c j i = u ∧ c j k = v)).card = 2 := by
    rw [hc]; decide
  have hmarg : ∀ (i : Fin 7) (u : Bool), (∑ x : Fin 7 → Bool, if x i = u then w x else 0) = 1/2 := by
    intro i u
    rw [hsum (fun x => x i = u), hone]
    norm_num
  obtain ⟨p, hp⟩ : ∃ p : EuclideanSpace ℝ (Fin 7), p = WithLp.toLp 2 ![1/2,1/2,1/2,0,1/2,1/2,1/2] := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (5/2) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr2 : r ^ 2 = 5/2 := by rw [hr]; exact Real.sq_sqrt (by norm_num)
  obtain ⟨u, hu⟩ : ∃ u : Fin 4 → EuclideanSpace ℝ (Fin 7), ∀ k, u k = r⁻¹ • (pt (c (Fin.natAdd 4 k)) - p) :=
    ⟨_, fun _ => rfl⟩
  have hip : ∀ (k : Fin 4) (j : Fin 8), inner ℝ (pt (c (Fin.natAdd 4 k)) - p) (pt (c j) - p)
      = if j = Fin.natAdd 4 k then (5/2 : ℝ) else if j.val < 4 then 0 else
          inner ℝ (pt (c (Fin.natAdd 4 k)) - p) (pt (c j) - p) := by
    intro k j
    by_cases h1 : j = Fin.natAdd 4 k
    · rw [if_pos h1, h1, PiLp.inner_apply]
      fin_cases k <;> simp [pt, hc, hp, Fin.sum_univ_succ, Fin.natAdd] <;> norm_num
    · rw [if_neg h1]
      by_cases h2 : j.val < 4
      · rw [if_pos h2, PiLp.inner_apply]
        obtain ⟨j', rfl⟩ : ∃ j' : Fin 4, j = Fin.castAdd 4 j' := ⟨⟨j.val, h2⟩, rfl⟩
        fin_cases k <;> fin_cases j' <;> simp [pt, hc, hp, Fin.sum_univ_succ, Fin.natAdd, Fin.castAdd] <;> norm_num
      · rw [if_neg h2]
  have hunit : ∀ k, ‖u k‖ = 1 := by
    intro k
    have h1 : ‖pt (c (Fin.natAdd 4 k)) - p‖ ^ 2 = 5/2 := by
      rw [← real_inner_self_eq_norm_sq, hip, if_pos rfl]
    have h2 : ‖pt (c (Fin.natAdd 4 k)) - p‖ = r := by
      rw [hr, ← h1, Real.sqrt_sq (norm_nonneg _)]
    rw [hu, norm_smul, h2, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_cancel₀ hr0.ne']
  obtain ⟨L, hL⟩ : ∃ L : Fin 4 → EuclideanSpace ℝ (Fin 7) → ℝ, ∀ k y, L k y = inner ℝ (u k) (y - p) :=
    ⟨_, fun _ _ => rfl⟩
  have hLc : ∀ k, ConvexOn ℝ Set.univ (L k) := by
    intro k
    have h1 : ConvexOn ℝ Set.univ (fun y => innerSL ℝ (u k) y + (- inner ℝ (u k) p)) :=
      ((innerSL ℝ (u k)).toLinearMap.convexOn convex_univ).add_const _
    have e : L k = fun y => innerSL ℝ (u k) y + (- inner ℝ (u k) p) := by
      funext y
      rw [hL, inner_sub_right, sub_eq_add_neg]
      rfl
    rw [e]; exact h1
  have hLl : ∀ k, LipschitzWith 1 (L k) := by
    intro k
    refine LipschitzWith.of_dist_le_mul (fun y z => ?_)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, hL, hL, ← inner_sub_right, sub_sub_sub_cancel_right, dist_eq_norm]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hunit, one_mul])
  obtain ⟨F, hF⟩ : ∃ F : EuclideanSpace ℝ (Fin 7) → ℝ, ∀ y, F y = max 0 (max (L 0 y) (max (L 1 y) (max (L 2 y) (L 3 y)))) :=
    ⟨_, fun _ => rfl⟩
  have hFeq : F = (fun _ => (0:ℝ)) ⊔ (L 0 ⊔ (L 1 ⊔ (L 2 ⊔ L 3))) := funext hF
  have hFc : ConvexOn ℝ Set.univ F := by
    rw [hFeq]
    exact (convexOn_const 0 convex_univ).sup ((hLc 0).sup ((hLc 1).sup ((hLc 2).sup (hLc 3))))
  have hFl : LipschitzWith 1 F := by
    have h1 := (LipschitzWith.const (0:ℝ) : LipschitzWith 0 (fun _ : EuclideanSpace ℝ (Fin 7) => (0:ℝ))).max
      ((hLl 0).max ((hLl 1).max ((hLl 2).max (hLl 3))))
    rw [show F = fun y => max 0 (max (L 0 y) (max (L 1 y) (max (L 2 y) (L 3 y)))) from funext hF]
    simpa using h1
  have hLA : ∀ (k : Fin 4) (j : Fin 8), j.val < 4 → L k (pt (c j)) = 0 := by
    intro k j hj
    have hne : j ≠ Fin.natAdd 4 k := by
      intro e; rw [e, Fin.val_natAdd] at hj; omega
    rw [hL, hu, real_inner_smul_left, hip, if_neg hne, if_pos hj, mul_zero]
  have hFA : ∀ j : Fin 8, j.val < 4 → F (pt (c j)) = 0 := by
    intro j hj
    rw [hF, hLA 0 j hj, hLA 1 j hj, hLA 2 j hj, hLA 3 j hj]
    simp
  have hF0 : ∀ y, 0 ≤ F y := fun y => by rw [hF]; exact le_max_left _ _
  have hLB : ∀ k : Fin 4, L k (pt (c (Fin.natAdd 4 k))) = r := by
    intro k
    rw [hL, hu, real_inner_smul_left, hip, if_pos rfl, ← hr2]
    field_simp
  have hFB : ∀ k : Fin 4, r ≤ F (pt (c (Fin.natAdd 4 k))) := by
    intro k
    rw [hF]
    conv_lhs => rw [← hLB k]
    fin_cases k <;> simp [le_max_iff]
  have key := h 7 2 le_rfl w
    (fun x => by rw [hw]; exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num))
    (by
      have := hsum (fun _ => True)
      simp only [if_true, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at this
      rw [this]; norm_num)
    (by
      intro S b hS
      rw [Finset.prod_congr rfl (fun i _ => hmarg i (b i)), Finset.prod_const,
        hsum (fun x => ∀ i ∈ S, x i = b i)]
      rcases Nat.lt_or_ge S.card 1 with h0 | h1
      · have : S = ∅ := Finset.card_eq_zero.mp (by omega)
        subst this
        simp
      · rcases Nat.lt_or_ge S.card 2 with h2 | h2
        · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
          subst hi
          simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton]
          rw [hone]; norm_num
        · obtain ⟨i, k, hik, hSik⟩ := Finset.card_eq_two.mp (show S.card = 2 by omega)
          subst hSik
          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
          rw [htwo i k hik, Finset.card_pair hik]; norm_num)
    F hFc hFl 0
    (by
      rw [hsum (fun x => F (pt x) ≤ 0)]
      have : Finset.univ.filter (fun j : Fin 8 => j.val < 4) ⊆ Finset.univ.filter (fun j => F (pt (c j)) ≤ 0) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, (hFA j hj.2).le⟩
      have h4 := Finset.card_le_card this
      rw [show (Finset.univ.filter (fun j : Fin 8 => j.val < 4)).card = 4 by decide] at h4
      have h5 : (4:ℝ) ≤ ((Finset.univ.filter (fun j => F (pt (c j)) ≤ 0)).card : ℝ) := by exact_mod_cast h4
      linarith)
    (by
      rw [hsum (fun x => 0 ≤ F (pt x)), Finset.filter_true_of_mem (fun j _ => hF0 _)]
      norm_num)
    (3/2) (by norm_num)
  rw [hsum (fun x => (3/2:ℝ) < |F (pt x) - 0|)] at key
  have h32 : (3/2 : ℝ) < r := by
    nlinarith [hr2, hr0]
  have hsub : Finset.univ.image (Fin.natAdd 4 : Fin 4 → Fin 8) ⊆ Finset.univ.filter (fun j => (3/2:ℝ) < |F (pt (c j)) - 0|) := by
    intro j hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [sub_zero, abs_of_nonneg (hF0 _)]
    exact lt_of_lt_of_le h32 (hFB k)
  have h4 := Finset.card_le_card hsub
  rw [show (Finset.univ.image (Fin.natAdd 4 : Fin 4 → Fin 8)).card = 4 by decide] at h4
  have h5 : (4:ℝ) ≤ ((Finset.univ.filter (fun j => (3/2:ℝ) < |F (pt (c j)) - 0|)).card : ℝ) := by exact_mod_cast h4
  have hexp : (4:ℝ) < Real.exp ((3/2)^2) := by
    have h1 := Real.add_one_le_exp (1:ℝ)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 : Real.exp 2 < Real.exp ((3/2)^2) := Real.exp_lt_exp.mpr (by norm_num)
    nlinarith
  have h6 : 2 * Real.exp (-((3/2)^2)) < 1/2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    linarith
  linarith
end OMAAux_S_mo_59886

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59886.main) := by exact @OMAAux_S_mo_59886.main_aux
