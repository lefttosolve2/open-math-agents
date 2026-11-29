import FormalConjectures.ErdosProblems.«503»

-- Shorter proof of Erdős Problem 503 — lower bound

open scoped EuclideanGeometry
open Finset

theorem OMA.solution : type_of% @Erdos503.erdos_503.variants.lower_bound := by
  classical
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨({0} : Set (ℝ^0)).ncard, ⟨{0}, ⟨⟨⟨0, rfl⟩⟩, fun _ hx _ hy _ _ hxy _ _ => absurd (hx.trans hy.symm) hxy⟩, rfl⟩, by simp⟩
  let g (a : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
    if h : (a : ℕ) < n then EuclideanSpace.single ⟨a, h⟩ (1 : ℝ)
    else WithLp.toLp 2 (fun _ : Fin n => (1 + Real.sqrt (n + 1)) / n)
  have hg (a b : Fin (n + 1)) (hab : a ≠ b) : ‖g a - g b‖ ^ 2 = 2 := by
    have ky (a b : Fin (n + 1)) (lt : (a : ℕ) < (b : ℕ)) : ‖g a - g b‖ ^ 2 = 2 := by
      have ha : (a : ℕ) < n := by have := b.2; omega
      rw [EuclideanSpace.real_norm_sq_eq]
      by_cases hb : (b : ℕ) < n
      · simp only [g, dif_pos ha, dif_pos hb, PiLp.sub_apply, PiLp.single_apply]
        have hne : (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := fun h => by rw [Fin.mk.injEq] at h; omega
        have ht (i : Fin n) : ((if i = ⟨a, ha⟩ then (1 : ℝ) else 0) - (if i = ⟨b, hb⟩ then 1 else 0)) ^ 2 =
            (if i = ⟨a, ha⟩ then (1 : ℝ) else 0) + (if i = ⟨b, hb⟩ then 1 else 0) := by
          split_ifs with h₁ h₂ <;> norm_num; exact hne (h₁.symm.trans h₂)
        simp only [ht, sum_add_distrib, sum_ite_eq', mem_univ, if_true]; norm_num
      · simp only [g, dif_pos ha, dif_neg hb, PiLp.sub_apply, PiLp.single_apply]
        have hu (t : ℝ) : ∑ x : Fin n, ((if x = ⟨a, ha⟩ then (1 : ℝ) else 0) - t) ^ 2 = 1 - 2 * t + n * t ^ 2 := by
          have ht (i : Fin n) : ((if i = ⟨a, ha⟩ then (1 : ℝ) else 0) - t) ^ 2 =
              (if i = ⟨a, ha⟩ then (1 - 2 * t : ℝ) else 0) + t ^ 2 := by split_ifs <;> ring
          simp only [ht, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        refine (hu _).trans ?_
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have hs : Real.sqrt ((n : ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
        have : (n : ℝ) * ((1 + Real.sqrt (n + 1)) / n) ^ 2 - 2 * ((1 + Real.sqrt (n + 1)) / n) = 1 := by
          field_simp; nlinarith
        linarith
    rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with h | h
    · exact ky a b h
    · rw [← neg_sub, norm_neg]; exact ky b a h
  set P := powersetCard 2 (univ : Finset (Fin (n + 1))) with hP
  let f (s : Finset (Fin (n + 1))) := ∑ a ∈ s, g a
  have hv (s) (hs : s ∈ P) (t) (ht : t ∈ P) (st : s ≠ t) :
      dist (f s) (f t) = Real.sqrt 2 ∨ dist (f s) (f t) = Real.sqrt 4 := by
    rw [hP, mem_powersetCard] at hs ht
    have pq : ‖f s - f t‖ ^ 2 = 2 ∨ ‖f s - f t‖ ^ 2 = 4 := by
      obtain ⟨i, j, ij, rfl⟩ := card_eq_two.mp hs.2
      obtain ⟨k, l, kl, rfl⟩ := card_eq_two.mp ht.2
      simp only [f, sum_pair ij, sum_pair kl]
      by_cases ik : i = k
      · subst ik; exact Or.inl (by rw [add_sub_add_left_eq_sub]; exact hg j l fun h => st (by rw [h]))
      by_cases il : i = l
      · subst il; exact Or.inl (by rw [add_comm (g k), add_sub_add_left_eq_sub]; exact hg j k fun h => st (by rw [h, pair_comm]))
      by_cases jk : j = k
      · subst jk; exact Or.inl (by rw [add_comm (g i), add_sub_add_left_eq_sub]; exact hg i l il)
      by_cases jl : j = l
      · subst jl; exact Or.inl (by rw [add_comm (g i), add_comm (g k), add_sub_add_left_eq_sub]; exact hg i k ik)
      right
      have h1 := hg i l il; have h2 := hg k j (Ne.symm jk); have h3 := hg i j ij
      have h4 := hg k l kl; have h5 := hg i k ik; have h6 := hg j l jl
      rw [norm_sub_sq_real] at h1 h2 h3 h4
      have hc : inner ℝ (g i - g k) (g j - g l) = 0 := by simp only [inner_sub_left, inner_sub_right]; linarith
      rw [show (g i + g j) - (g k + g l) = (g i - g k) + (g j - g l) by abel, norm_add_sq_real, hc, h5, h6]
      norm_num
    exact pq.imp (fun h => by rw [dist_eq_norm, ← h, Real.sqrt_sq (norm_nonneg _)])
      (fun h => by rw [dist_eq_norm, ← h, Real.sqrt_sq (norm_nonneg _)])
  have hi : Set.InjOn f P := fun s hs t ht hfst => by_contra fun hn' => by
    have h := hv s hs t ht hn'; rw [hfst, dist_self] at h
    rcases h with h | h <;> linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2), Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 4)]
  refine ⟨((P.image f : Finset _) : Set _).ncard, ⟨(P.image f : Set _), ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · obtain ⟨s, hs⟩ := card_pos.mp (by rw [hP, card_powersetCard, card_univ, Fintype.card_fin]; exact Nat.choose_pos (by omega))
    exact ⟨⟨f s, mem_coe.mpr (mem_image_of_mem f hs)⟩⟩
  · rintro _ hx _ hy _ hz hxy hyz hxz
    obtain ⟨s, hs, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨t, ht, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    obtain ⟨u, hu, rfl⟩ := mem_image.1 (mem_coe.1 hz)
    unfold IsIsosceles
    rcases hv s hs t ht (fun h => hxy (by rw [h])) with h1 | h1 <;>
    rcases hv t ht u hu (fun h => hyz (by rw [h])) with h2 | h2 <;>
    rcases hv u hu s hs (fun h => hxz (by rw [h])) with h3 | h3
    all_goals first
      | exact Or.inl (h1.trans h2.symm)
      | exact Or.inr (Or.inl (h2.trans h3.symm))
      | exact Or.inr (Or.inr (h3.trans h1.symm))
  · rw [Set.ncard_coe_finset, card_image_of_injOn hi, hP, card_powersetCard, card_univ, Fintype.card_fin]
