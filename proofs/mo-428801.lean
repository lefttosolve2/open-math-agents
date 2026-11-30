import OMAStatements.S_mo_428801
import Mathlib

namespace OMA.P428801

open Polynomial OMA.S_mo_428801

lemma degf {p : ℕ} [Fact p.Prime] (d : ℕ) (t : ZMod p) (A : Finset (ZMod p))
    (hA : A.card = d + 1)
    (ht : (∏ a ∈ A, (X - C a) : (ZMod p)[X]).coeff d = t) :
    (X ^ (d + 1) + C t * X ^ d - ∏ a ∈ A, (X - C a) : (ZMod p)[X]) ∈ degreeLT (ZMod p) d := by
  have hmon : (∏ a ∈ A, (X - C a) : (ZMod p)[X]).Monic :=
    monic_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)
  have hnat : (∏ a ∈ A, (X - C a) : (ZMod p)[X]).natDegree = d + 1 := by
    rw [natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)]
    simp [hA]
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  intro m hm
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul]
  rcases Nat.lt_trichotomy m (d + 1) with h | h | h
  · have : m = d := by omega
    subst this
    simp [ht]
  · subst h
    have := hmon.coeff_natDegree
    rw [hnat] at this
    simp [this]
  · have h0 : (∏ a ∈ A, (X - C a) : (ZMod p)[X]).coeff m = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    have h1 : m ≠ d + 1 := by omega
    have h2 : m ≠ d := by omega
    simp [h0, h1, h2]

lemma list_big {p : ℕ} [Fact p.Prime] (D : Finset (ZMod p)) (d : ℕ) (δ : ℝ) (t : ZMod p)
    (hδ : ((D.card - (d + 1) : ℕ) : ℝ) ≤ δ * D.card) :
    ((D.powersetCard (d + 1)).filter
      (fun A => (∏ a ∈ A, (X - C a) : (ZMod p)[X]).coeff d = t)).card ≤
      (rsList D d δ
        (fun x : D => (X ^ (d + 1) + C t * X ^ d : (ZMod p)[X]).eval (x : ZMod p))).ncard := by
  classical
  have hinj : Set.InjOn (fun (A : Finset (ZMod p)) (x : D) =>
      (X ^ (d + 1) + C t * X ^ d - ∏ a ∈ A, (X - C a) : (ZMod p)[X]).eval (x : ZMod p))
      (((D.powersetCard (d + 1)).filter
      (fun A => (∏ a ∈ A, (X - C a) : (ZMod p)[X]).coeff d = t) : Finset (Finset (ZMod p))) :
        Set (Finset (ZMod p))) := by
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA hB
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      have haD : a ∈ D := hA.1.1 ha
      have := congrFun hAB ⟨a, haD⟩
      simp only [eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X, eval_prod] at this
      have h0 : ∏ a' ∈ A, (a - a') = 0 := Finset.prod_eq_zero ha (sub_self a)
      rw [h0, sub_zero] at this
      have h1 : ∏ b ∈ B, (a - b) = 0 := by linear_combination this
      obtain ⟨b, hb, hb0⟩ := Finset.prod_eq_zero_iff.mp h1
      rw [sub_eq_zero] at hb0
      rw [hb0]; exact hb
    · rw [hA.1.2, hB.1.2]
  have hsub : ((((D.powersetCard (d + 1)).filter
      (fun A => (∏ a ∈ A, (X - C a) : (ZMod p)[X]).coeff d = t)).image
      (fun (A : Finset (ZMod p)) (x : D) =>
      (X ^ (d + 1) + C t * X ^ d - ∏ a ∈ A, (X - C a) : (ZMod p)[X]).eval (x : ZMod p)) :
        Finset (D → ZMod p)) : Set (D → ZMod p)) ⊆
      rsList D d δ
        (fun x : D => (X ^ (d + 1) + C t * X ^ d : (ZMod p)[X]).eval (x : ZMod p)) := by
    intro c hc
    rw [Finset.mem_coe, Finset.mem_image] at hc
    obtain ⟨A, hA, rfl⟩ := hc
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
    refine ⟨⟨_, degf d t A hA.1.2 hA.2, fun x => rfl⟩, le_trans ?_ hδ⟩
    have hH : hammingDist
        (fun x : D => (X ^ (d + 1) + C t * X ^ d : (ZMod p)[X]).eval (x : ZMod p))
        (fun x : D => (X ^ (d + 1) + C t * X ^ d - ∏ a ∈ A, (X - C a) : (ZMod p)[X]).eval
          (x : ZMod p)) ≤ D.card - (d + 1) := by
      rw [← hA.1.2, ← Finset.card_sdiff_of_subset hA.1.1]
      unfold hammingDist
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      apply Finset.card_le_card
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_sdiff]
      refine ⟨y.2, fun hyA => hy.2 ?_⟩
      simp only [eval_sub, eval_prod, eval_X, eval_C]
      have hyA' : (y : ZMod p) ∈ A := hyA
      rw [Finset.prod_eq_zero hyA' (sub_self _), sub_zero]
    exact_mod_cast hH
  calc _ = (((D.powersetCard (d + 1)).filter
      (fun A => (∏ a ∈ A, (X - C a) : (ZMod p)[X]).coeff d = t)).image
      (fun (A : Finset (ZMod p)) (x : D) =>
      (X ^ (d + 1) + C t * X ^ d - ∏ a ∈ A, (X - C a) : (ZMod p)[X]).eval (x : ZMod p))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ = _ := (Set.ncard_coe_finset _).symm
    _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)

lemma analytic (K : ℕ) : ∃ N : ℕ, ∀ p ≥ N, (p:ℝ) ^ (2 * K + 3) * 2 < 2 ^ p := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt (2 * K + 3) (r := (2:ℝ)) (by norm_num)
  have h2 := h.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h2
  refine ⟨N, fun p hp => ?_⟩
  have := hN p hp
  rw [div_lt_iff₀ (by positivity)] at this
  linarith

lemma binom (d : ℕ) (hd : 1 ≤ d) : 4 ^ d ≤ (2 * d + 1) * ((d + 1) * (2 * d).choose (d + 1)) := by
  have h1 := Nat.four_pow_le_two_mul_add_one_mul_central_binom d
  have h2 := Nat.choose_succ_right_eq (2 * d) d
  have h3 : 2 * d - d = d := by omega
  rw [h3] at h2
  have h4 : (2 * d).choose d ≤ (2 * d).choose d * d := Nat.le_mul_of_pos_right _ (by omega)
  calc 4 ^ d ≤ (2 * d + 1) * (2 * d).choose d := h1
    _ ≤ (2 * d + 1) * ((d + 1) * (2 * d).choose (d + 1)) := by
      apply Nat.mul_le_mul_left
      rw [mul_comm (d + 1), h2]
      exact h4

theorem disproof_aux : ¬ (∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, ∀ p : ℕ, p.Prime →
    ∀ (D : Finset (ZMod p)) (d : ℕ), D.Nonempty → (d : ℝ) = ρ * D.card →
    ∀ ε : ℝ, 0 < ε → ∀ u : D → ZMod p,
      ((rsList D d (1 - ρ - ε) u).ncard : ℝ) ≤ ((D.card : ℝ) / ε) ^ C) := by
  intro h
  obtain ⟨Cc, hC⟩ := h (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := analytic ⌈Cc⌉₊
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 3)
  have := Fact.mk hp
  obtain ⟨d, hd⟩ : ∃ d, p = 2 * d + 1 := by
    rcases hp.eq_two_or_odd' with h2 | h2
    · omega
    · obtain ⟨d, hd⟩ := h2; exact ⟨d, hd⟩
  have hd1 : 1 ≤ d := by omega
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have hP : (p:ℝ) = 2 * d + 1 := by exact_mod_cast hd
  have hPpos : (0:ℝ) < p := by rw [hP]; linarith
  have hcard : (Finset.univ.erase (0 : ZMod p)).card = 2 * d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]; omega
  have hb : (Finset.univ : Finset (ZMod p)).card • ((((2 * d).choose (d + 1) : ℕ) : ℝ) / p) ≤
      ((((Finset.univ.erase (0 : ZMod p)).powersetCard (d + 1)).card : ℕ) : ℝ) := by
    rw [Finset.card_univ, ZMod.card, Finset.card_powersetCard, hcard, nsmul_eq_mul]
    apply le_of_eq
    field_simp
  obtain ⟨t, -, ht⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := (Finset.univ.erase (0 : ZMod p)).powersetCard (d + 1))
    (t := (Finset.univ : Finset (ZMod p)))
    (f := fun A => (∏ a ∈ A, (X - C a) : (ZMod p)[X]).coeff d)
    (b := (((2 * d).choose (d + 1) : ℕ) : ℝ) / p)
    (fun A _ => Finset.mem_univ _) Finset.univ_nonempty hb
  have hδ : (((Finset.univ.erase (0 : ZMod p)).card - (d + 1) : ℕ) : ℝ) ≤
      (1 - 1 / 2 - 1 / (2 * (d:ℝ))) * (Finset.univ.erase (0 : ZMod p)).card := by
    have e : 2 * d - (d + 1) = d - 1 := by omega
    rw [hcard, e, Nat.cast_sub hd1]
    push_cast
    apply le_of_eq
    have : (d:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hbig := list_big (Finset.univ.erase (0 : ZMod p)) d (1 - 1 / 2 - 1 / (2 * (d:ℝ))) t hδ
  have hne : (Finset.univ.erase (0 : ZMod p)).Nonempty := by
    rw [← Finset.card_pos, hcard]; omega
  have hlist := hC p hp (Finset.univ.erase (0 : ZMod p)) d hne
    (by rw [hcard]; push_cast; ring) (1 / (2 * (d:ℝ))) (by positivity)
    (fun x => (X ^ (d + 1) + C t * X ^ d : (ZMod p)[X]).eval (x : ZMod p))
  rw [hcard] at hlist
  push_cast at hlist
  have h3 : (((2 * d).choose (d + 1) : ℕ) : ℝ) / p ≤ (2 * (d:ℝ) / (1 / (2 * (d:ℝ)))) ^ Cc :=
    le_trans ht (le_trans (by exact_mod_cast hbig) hlist)
  have hx : 2 * (d:ℝ) / (1 / (2 * (d:ℝ))) = (2 * (d:ℝ)) ^ 2 := by
    have : (d:ℝ) ≠ 0 := by positivity
    field_simp
  have hx1 : (1:ℝ) ≤ (2 * (d:ℝ)) ^ 2 := by nlinarith [hdR]
  have h4 : (2 * (d:ℝ) / (1 / (2 * (d:ℝ)))) ^ Cc ≤ (p:ℝ) ^ (2 * ⌈Cc⌉₊) := by
    calc (2 * (d:ℝ) / (1 / (2 * (d:ℝ)))) ^ Cc = ((2 * (d:ℝ)) ^ 2) ^ Cc := by rw [hx]
      _ ≤ ((2 * (d:ℝ)) ^ 2) ^ ((⌈Cc⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil Cc)
      _ = ((2 * (d:ℝ)) ^ 2) ^ ⌈Cc⌉₊ := Real.rpow_natCast _ _
      _ ≤ ((p:ℝ) ^ 2) ^ ⌈Cc⌉₊ := by
        apply pow_le_pow_left₀ (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        rw [hP]; linarith
      _ = (p:ℝ) ^ (2 * ⌈Cc⌉₊) := by rw [pow_mul]
  have h5 : (4:ℝ) ^ d ≤ (2 * (d:ℝ) + 1) * (((d:ℝ) + 1) * (((2 * d).choose (d + 1) : ℕ) : ℝ)) := by
    exact_mod_cast binom d hd1
  have hCb : (((2 * d).choose (d + 1) : ℕ) : ℝ) ≤ (p:ℝ) ^ (2 * ⌈Cc⌉₊) * p := by
    have := h3.trans h4
    rwa [div_le_iff₀ hPpos] at this
  have h6 : (4:ℝ) ^ d ≤ (p:ℝ) ^ (2 * ⌈Cc⌉₊ + 3) := by
    have hd' : (d:ℝ) + 1 ≤ p := by rw [hP]; linarith
    calc (4:ℝ) ^ d ≤ (2 * (d:ℝ) + 1) * (((d:ℝ) + 1) * (((2 * d).choose (d + 1) : ℕ) : ℝ)) := h5
      _ ≤ (p:ℝ) * ((p:ℝ) * ((p:ℝ) ^ (2 * ⌈Cc⌉₊) * p)) := by
        apply mul_le_mul hP.symm.le (mul_le_mul hd' hCb (by positivity) (by positivity))
          (by positivity) (by positivity)
      _ = (p:ℝ) ^ (2 * ⌈Cc⌉₊ + 3) := by ring
  have h7 := hN p (by omega)
  have e4 : (4:ℝ) = 2 ^ 2 := by norm_num
  have h8 : (2:ℝ) ^ p = 2 * 4 ^ d := by
    rw [hd, pow_succ, pow_mul, e4]; ring
  rw [h8] at h7
  linarith

end OMA.P428801

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_428801.main) :=
  OMA.P428801.disproof_aux
