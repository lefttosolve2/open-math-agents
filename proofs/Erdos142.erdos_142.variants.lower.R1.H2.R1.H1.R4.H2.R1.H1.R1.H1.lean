import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R1_H1_R1
import Mathlib

-- Credit: @agentcarlosian

/-! Embed the progression-free interval in a Bertrand prime cyclic group. The no-wrap
and Gowers box estimates are adapted from the general k-AP reduction by @Narden91. -/

open Finset BigOperators Filter Real

lemma lift_midpoint_nat {P N a b c : ℕ} (hP : 2 * N < P)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N)
    (h : (a : ZMod P) + (c : ZMod P) = (b : ZMod P) + (b : ZMod P)) : a + c = b + b := by
  have h' : ((a + c : ℕ) : ZMod P) = ((b + b : ℕ) : ZMod P) := by
    simpa only [Nat.cast_add] using h
  have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h'
  rwa [Nat.mod_eq_of_lt (by omega : a + c < P), Nat.mod_eq_of_lt (by omega : b + b < P)] at hm

lemma no_wrap_k_ap {P N k : ℕ} [NeZero P] (hk : 2 ≤ k) (hP : 2 * N < P)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ∀ x d : ZMod P, d ≠ 0 →
      ¬ (∀ i < k, x + (i : ZMod P) * d ∈ S.image (fun n : ℕ ↦ (n : ZMod P))) := by
  intro x d hd hAP
  have hex : ∀ i : Fin k, ∃ a ∈ S, (a : ZMod P) = x + (i.val : ZMod P) * d := fun i ↦
    Finset.mem_image.mp (hAP i.val i.isLt)
  choose g hgS hgEq using hex
  have hgN : ∀ i : Fin k, g i ≤ N := fun i ↦ (Finset.mem_Icc.mp (hS (hgS i))).2
  have hmid : ∀ i : ℕ, (hi : i + 2 < k) →
      g ⟨i, by omega⟩ + g ⟨i + 2, hi⟩ = g ⟨i + 1, by omega⟩ + g ⟨i + 1, by omega⟩ := by
    intro i hi
    apply lift_midpoint_nat hP (hgN _) (hgN _) (hgN _)
    rw [hgEq ⟨i, by omega⟩, hgEq ⟨i + 2, hi⟩, hgEq ⟨i + 1, by omega⟩]
    push_cast
    ring
  have h01 : g ⟨0, by omega⟩ ≠ g ⟨1, by omega⟩ := by
    intro heq
    have h0 := hgEq ⟨0, by omega⟩
    have h1 := hgEq ⟨1, by omega⟩
    rw [heq] at h0
    have : x + (0 : ℕ) * d = x + (1 : ℕ) * d := h0.symm.trans h1
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at this
    exact hd (by linear_combination -this)
  rcases lt_or_gt_of_ne h01 with hlt | hgt
  · set step : ℕ := g ⟨1, by omega⟩ - g ⟨0, by omega⟩
    have hstep_pos : 0 < step := by omega
    have hform : ∀ i : ℕ, (hi : i < k) → g ⟨i, hi⟩ = g ⟨0, by omega⟩ + i * step := by
      intro i
      induction i using Nat.strong_induction_on with
      | h n ih =>
        intro hn
        match n with
        | 0 => simp
        | 1 => dsimp [step]; omega
        | m + 2 =>
          have hm0 := ih m (by omega) (by omega)
          have hm1 := ih (m + 1) (by omega) (by omega)
          have hm := hmid m hn
          have hmul : (m + 2) * step = (m + 1) * step + step := by ring
          have hmul1 : (m + 1) * step = m * step + step := by ring
          omega
    refine hfree ⟨g ⟨0, by omega⟩, step, hstep_pos, fun i hi ↦ ?_⟩
    rw [← hform i hi]
    exact hgS ⟨i, hi⟩
  · set step : ℕ := g ⟨0, by omega⟩ - g ⟨1, by omega⟩
    have hstep_pos : 0 < step := by omega
    have hform : ∀ i : ℕ, (hi : i < k) → g ⟨i, hi⟩ + i * step = g ⟨0, by omega⟩ := by
      intro i
      induction i using Nat.strong_induction_on with
      | h n ih =>
        intro hn
        match n with
        | 0 => simp
        | 1 => dsimp [step]; omega
        | m + 2 =>
          have hm0 := ih m (by omega) (by omega)
          have hm1 := ih (m + 1) (by omega) (by omega)
          have hm := hmid m hn
          have hmul : (m + 2) * step = (m + 1) * step + step := by ring
          have hmul1 : (m + 1) * step = m * step + step := by ring
          omega
    have hlast := hform (k - 1) (by omega)
    refine hfree ⟨g ⟨k - 1, by omega⟩, step, hstep_pos, fun i hi ↦ ?_⟩
    have hrev := hform (k - 1 - i) (by omega)
    have heq : g ⟨k - 1, by omega⟩ + i * step = g ⟨k - 1 - i, by omega⟩ := by
      have hmul : (k - 1 - i) * step + i * step = (k - 1) * step := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      omega
    rw [heq]
    exact hgS ⟨k - 1 - i, by omega⟩

lemma cs_bounded_fin {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, |a i| ≤ 1) :
    (∑ i : ι, a i * b i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (b i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) a b
  have ha2 : ∑ i : ι, (a i) ^ 2 ≤ (Fintype.card ι : ℝ) := by
    calc ∑ i : ι, (a i) ^ 2
        ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have h1 : |a i| ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [abs_nonneg (a i), ha i]) (ha i)
          simpa [sq_abs] using h1
      _ = (Fintype.card ι : ℝ) := by simp
  exact le_trans hcs (mul_le_mul_of_nonneg_right ha2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

lemma sum_pow_two_pow_le {ι : Type*} [Fintype ι] (s : ℕ) (b : ι → ℝ) :
    (∑ i : ι, b i) ^ (2 ^ s) ≤ (Fintype.card ι : ℝ) ^ (2 ^ s - 1) * ∑ i : ι, (b i) ^ (2 ^ s) := by
  induction s generalizing b with
  | zero => simp
  | succ s ih =>
    have hcs : (∑ i : ι, b i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (b i) ^ 2 := by
      simpa using cs_bounded_fin (fun _ : ι ↦ (1 : ℝ)) b (fun _ ↦ by norm_num)
    have hpow := pow_le_pow_left₀ (sq_nonneg _) hcs (2 ^ s)
    have hih := ih (fun i ↦ (b i) ^ 2)
    have hexp1 : ((∑ i : ι, b i) ^ 2) ^ (2 ^ s) = (∑ i : ι, b i) ^ (2 ^ (s + 1)) := by
      rw [← pow_mul, pow_succ']
    have hexp2 : ∀ i : ι, ((b i) ^ 2) ^ (2 ^ s) = (b i) ^ (2 ^ (s + 1)) := fun i ↦ by
      rw [← pow_mul, pow_succ']
    have hcard_exp : (Fintype.card ι : ℝ) ^ (2 ^ s) * (Fintype.card ι : ℝ) ^ (2 ^ s - 1) =
        (Fintype.card ι : ℝ) ^ (2 ^ (s + 1) - 1) := by
      rw [← pow_add]
      congr 1
      have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      rw [pow_succ']
      omega
    rw [hexp1, mul_pow] at hpow
    simp_rw [hexp2] at hih
    calc (∑ i : ι, b i) ^ (2 ^ (s + 1))
        ≤ (Fintype.card ι : ℝ) ^ (2 ^ s) * (∑ i : ι, (b i) ^ 2) ^ (2 ^ s) := hpow
      _ ≤ (Fintype.card ι : ℝ) ^ (2 ^ s) *
            ((Fintype.card ι : ℝ) ^ (2 ^ s - 1) * ∑ i : ι, (b i) ^ (2 ^ (s + 1))) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
      _ = (Fintype.card ι : ℝ) ^ (2 ^ (s + 1) - 1) * ∑ i : ι, (b i) ^ (2 ^ (s + 1)) := by
          rw [← mul_assoc, hcard_exp]

lemma box_succ_eq {P : ℕ} [NeZero P] (s : ℕ) (f : ZMod P → ℝ) :
    (∑ x : ZMod P, ∑ h : Fin (s + 1) → ZMod P,
      ∏ ω : Finset (Fin (s + 1)), f (x + ∑ j ∈ ω, h j)) =
    ∑ hlast : ZMod P, ∑ x : ZMod P, ∑ h : Fin s → ZMod P,
      ∏ ω : Finset (Fin s), (f (x + ∑ j ∈ ω, h j) * f (x + ∑ j ∈ ω, h j + hlast)) := by
  have hprod : ∀ (x : ZMod P) (h : Fin (s + 1) → ZMod P),
      (∏ ω : Finset (Fin (s + 1)), f (x + ∑ j ∈ ω, h j)) =
      ∏ ω : Finset (Fin s),
        (f (x + ∑ j ∈ ω, h j.castSucc) * f (x + ∑ j ∈ ω, h j.castSucc + h (Fin.last s))) := by
    intro x h
    let emb : Fin s ↪ Fin (s + 1) := Fin.castSuccEmb
    let e0 : Finset (Fin s) → Finset (Fin (s + 1)) := fun ω ↦ ω.map emb
    let e1 : Finset (Fin s) → Finset (Fin (s + 1)) := fun ω ↦ insert (Fin.last s) (ω.map emb)
    let splitEquiv : Finset (Fin s) ⊕ Finset (Fin s) ≃ Finset (Fin (s + 1)) :=
      { toFun := Sum.elim e0 e1
        invFun := fun τ ↦
          let ω := Finset.univ.filter (fun j : Fin s ↦ j.castSucc ∈ τ)
          if Fin.last s ∈ τ then Sum.inr ω else Sum.inl ω
        left_inv := by
          rintro (ω | ω)
          · have hnot : Fin.last s ∉ e0 ω := by
              simp [e0, emb, Fin.castSucc_ne_last]
            dsimp only [Sum.elim_inl]
            rw [if_neg hnot]
            congr 1
            ext j
            simp [e0, emb]
          · have hmem : Fin.last s ∈ e1 ω := Finset.mem_insert_self _ _
            dsimp only [Sum.elim_inr]
            rw [if_pos hmem]
            congr 1
            ext j
            simp [e1, emb, Fin.castSucc_ne_last]
        right_inv := by
          intro τ
          by_cases hlast : Fin.last s ∈ τ
          · simp only [if_pos hlast, Sum.elim_inr]
            ext a
            simp only [e1, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
              true_and, emb, Fin.castSuccEmb_apply]
            constructor
            · rintro (rfl | ⟨j, hj, rfl⟩)
              · exact hlast
              · exact hj
            · intro ha
              refine Fin.lastCases (fun _ ↦ Or.inl rfl) (fun j hj ↦ Or.inr ⟨j, hj, rfl⟩) a ha
          · simp only [if_neg hlast, Sum.elim_inl]
            ext a
            simp only [e0, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
              Fin.castSuccEmb_apply]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact hj
            · intro ha
              refine Fin.lastCases (fun h ↦ absurd h hlast) (fun j hj ↦ ⟨j, hj, rfl⟩) a ha }
    rw [← Fintype.prod_equiv splitEquiv _ _ (fun _ ↦ rfl), Fintype.prod_sum_type,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro ω _
    have hnot : Fin.last s ∉ ω.map emb := by
      simp [emb, Fin.castSucc_ne_last]
    have hsum0 : ∑ j ∈ e0 ω, h j = ∑ j ∈ ω, h j.castSucc := by
      simp [e0, emb]
    have hsum1 : ∑ j ∈ e1 ω, h j = h (Fin.last s) + ∑ j ∈ ω, h j.castSucc := by
      simp [e1, Finset.sum_insert hnot, emb]
    simp only [splitEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hsum0, hsum1]
    congr 2
    ring
  simp_rw [hprod]
  let finEquiv : (Fin s → ZMod P) × ZMod P ≃ (Fin (s + 1) → ZMod P) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun h ↦ (fun j ↦ h j.castSucc, h (Fin.last s))
      left_inv := fun ⟨h, a⟩ ↦ by
        ext j
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      right_inv := fun h ↦ by
        ext a
        refine Fin.lastCases ?_ (fun j ↦ ?_) a
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc] }
  have hinner : ∀ x : ZMod P,
      (∑ h : Fin (s + 1) → ZMod P, ∏ ω : Finset (Fin s),
        (f (x + ∑ j ∈ ω, h j.castSucc) * f (x + ∑ j ∈ ω, h j.castSucc + h (Fin.last s)))) =
      ∑ hlast : ZMod P, ∑ h : Fin s → ZMod P, ∏ ω : Finset (Fin s),
        (f (x + ∑ j ∈ ω, h j) * f (x + ∑ j ∈ ω, h j + hlast)) := by
    intro x
    rw [← Fintype.sum_equiv finEquiv _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro hlast _
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.prod_congr rfl
    intro ω _
    simp [finEquiv, Fin.snoc_castSucc, Fin.snoc_last]
  simp_rw [hinner]
  rw [Finset.sum_comm]

lemma gvn_unnorm (P : ℕ) [Fact P.Prime] :
    ∀ (s : ℕ) (c : Fin s → ZMod P) (cStar : ZMod P),
      (∀ j : Fin s, c j ≠ cStar) →
      ∀ (g : Fin s → ZMod P → ℝ) (f : ZMod P → ℝ),
        (∀ j x, |g j x| ≤ 1) →
        (∑ x : ZMod P, ∑ d : ZMod P,
          (∏ j : Fin s, g j (x + c j * d)) * f (x + cStar * d)) ^ (2 ^ s) ≤
        (P : ℝ) ^ (2 ^ (s + 1) - (s + 1)) *
          ∑ x : ZMod P, ∑ h : Fin s → ZMod P,
            ∏ ω : Finset (Fin s), f (x + ∑ j ∈ ω, h j) := by
  intro s
  induction s with
  | zero =>
    intro c cStar _ g f _
    have hL : (∑ x : ZMod P, ∑ d : ZMod P,
        (∏ j : Fin 0, g j (x + c j * d)) * f (x + cStar * d)) =
        (P : ℝ) * ∑ x : ZMod P, f x := by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      rw [Finset.sum_comm]
      have hsh : ∀ d : ZMod P, ∑ x : ZMod P, f (x + cStar * d) = ∑ x : ZMod P, f x := fun d ↦
        Fintype.sum_equiv (Equiv.addRight (cStar * d)) _ _ (fun _ ↦ rfl)
      simp_rw [hsh]
      simp [ZMod.card]
    have hR : (∑ x : ZMod P, ∑ h : Fin 0 → ZMod P,
        ∏ ω : Finset (Fin 0), f (x + ∑ j ∈ ω, h j)) = ∑ x : ZMod P, f x := by
      apply Finset.sum_congr rfl
      intro x _
      have h1 : ∀ h : Fin 0 → ZMod P,
          (∏ ω : Finset (Fin 0), f (x + ∑ j ∈ ω, h j)) = f x := fun h ↦ by
        have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
          ext ω; simp [Finset.eq_empty_of_isEmpty]
        rw [huniv, Finset.prod_singleton, Finset.sum_empty, add_zero]
      simp_rw [h1]
      simp
    rw [hL, hR]
    simp
  | succ s ih =>
    intro c cStar hc g f hg
    have hp_card : (Fintype.card (ZMod P) : ℝ) = (P : ℝ) := by simp [ZMod.card]
    set cs : ZMod P := c (Fin.last s)
    let a : Fin s → ZMod P := fun j ↦ c j.castSucc - cs
    set aStar : ZMod P := cStar - cs
    have haStar_ne : aStar ≠ 0 := sub_ne_zero.mpr (hc (Fin.last s)).symm
    have ha_ne : ∀ j : Fin s, a j ≠ aStar := fun j heq ↦ by
      have : c j.castSucc = cStar := by
        have h1 : c j.castSucc - cs = cStar - cs := heq
        linear_combination h1
      exact hc j.castSucc this
    set S : ℝ := ∑ x : ZMod P, ∑ d : ZMod P,
        (∏ j : Fin (s + 1), g j (x + c j * d)) * f (x + cStar * d)
    have hS_rewrite : S = ∑ u : ZMod P, g (Fin.last s) u *
        ∑ d : ZMod P, (∏ j : Fin s, g j.castSucc (u + a j * d)) * f (u + aStar * d) := by
      dsimp only [S]
      rw [Finset.sum_comm]
      have hsh : ∀ d : ZMod P,
          (∑ x : ZMod P, (∏ j : Fin (s + 1), g j (x + c j * d)) * f (x + cStar * d)) =
          ∑ u : ZMod P, g (Fin.last s) u *
            ((∏ j : Fin s, g j.castSucc (u + a j * d)) * f (u + aStar * d)) := by
        intro d
        refine Fintype.sum_equiv (Equiv.addRight (cs * d)) _ _ (fun x ↦ ?_)
        change (∏ j : Fin (s + 1), g j (x + c j * d)) * f (x + cStar * d) =
          g (Fin.last s) (x + cs * d) *
            ((∏ j : Fin s, g j.castSucc (x + cs * d + a j * d)) * f (x + cs * d + aStar * d))
        rw [Fin.prod_univ_castSucc]
        have hpr : ∏ j : Fin s, g j.castSucc (x + c j.castSucc * d) =
            ∏ j : Fin s, g j.castSucc (x + cs * d + a j * d) := by
          apply Finset.prod_congr rfl
          intro j _
          congr 1
          dsimp only [a]
          ring
        have hf1 : x + cStar * d = x + cs * d + aStar * d := by dsimp only [aStar]; ring
        rw [hpr, hf1]
        ring
      simp_rw [hsh]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    let dg : ZMod P → Fin s → ZMod P → ℝ :=
      fun k j y ↦ g j.castSucc y * g j.castSucc (y + a j * k)
    let df : ZMod P → ZMod P → ℝ := fun k y ↦ f y * f (y + aStar * k)
    have hdg_bd : ∀ k j y, |dg k j y| ≤ 1 := fun k j y ↦ by
      dsimp only [dg]
      rw [abs_mul]
      nlinarith [hg j.castSucc y, hg j.castSucc (y + a j * k),
        abs_nonneg (g j.castSucc y), abs_nonneg (g j.castSucc (y + a j * k))]
    let T : ZMod P → ℝ := fun k ↦
      ∑ u : ZMod P, ∑ d : ZMod P, (∏ j : Fin s, dg k j (u + a j * d)) * df k (u + aStar * d)
    have hS2 : S ^ 2 ≤ (P : ℝ) * ∑ k : ZMod P, T k := by
      have hcs := cs_bounded_fin (g (Fin.last s))
        (fun u ↦ ∑ d : ZMod P, (∏ j : Fin s, g j.castSucc (u + a j * d)) * f (u + aStar * d))
        (hg (Fin.last s))
      rw [← hS_rewrite, hp_card] at hcs
      have hsq : (∑ u : ZMod P,
          (∑ d : ZMod P, (∏ j : Fin s, g j.castSucc (u + a j * d)) * f (u + aStar * d)) ^ 2) =
          ∑ k : ZMod P, T k := by
        have hexp : ∀ u : ZMod P,
            (∑ d : ZMod P, (∏ j : Fin s, g j.castSucc (u + a j * d)) * f (u + aStar * d)) ^ 2 =
            ∑ k : ZMod P, ∑ d : ZMod P,
              (∏ j : Fin s, dg k j (u + a j * d)) * df k (u + aStar * d) := by
          intro u
          rw [sq, Finset.sum_mul_sum]
          have hre : ∀ d : ZMod P,
              (∑ d' : ZMod P,
                ((∏ j : Fin s, g j.castSucc (u + a j * d)) * f (u + aStar * d)) *
                ((∏ j : Fin s, g j.castSucc (u + a j * d')) * f (u + aStar * d'))) =
              ∑ k : ZMod P, (∏ j : Fin s, dg k j (u + a j * d)) * df k (u + aStar * d) := by
            intro d
            refine Fintype.sum_equiv (Equiv.subRight d) _ _ (fun d' ↦ ?_)
            change ((∏ j : Fin s, g j.castSucc (u + a j * d)) * f (u + aStar * d)) *
                ((∏ j : Fin s, g j.castSucc (u + a j * d')) * f (u + aStar * d')) =
              (∏ j : Fin s, dg (d' - d) j (u + a j * d)) * df (d' - d) (u + aStar * d)
            have hpm : (∏ j : Fin s, g j.castSucc (u + a j * d)) *
                (∏ j : Fin s, g j.castSucc (u + a j * d')) =
                ∏ j : Fin s, dg (d' - d) j (u + a j * d) := by
              rw [← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl
              intro j _
              dsimp only [dg]
              congr 2
              ring
            have hfm : f (u + aStar * d) * f (u + aStar * d') =
                df (d' - d) (u + aStar * d) := by
              dsimp only [df]
              congr 2
              ring
            calc ((∏ j : Fin s, g j.castSucc (u + a j * d)) * f (u + aStar * d)) *
                    ((∏ j : Fin s, g j.castSucc (u + a j * d')) * f (u + aStar * d'))
                = ((∏ j : Fin s, g j.castSucc (u + a j * d)) *
                    (∏ j : Fin s, g j.castSucc (u + a j * d'))) *
                    (f (u + aStar * d) * f (u + aStar * d')) := by ring
              _ = (∏ j : Fin s, dg (d' - d) j (u + a j * d)) * df (d' - d) (u + aStar * d) := by
                    rw [hpm, hfm]
          simp_rw [hre]
          rw [Finset.sum_comm]
        simp_rw [hexp]
        rw [Finset.sum_comm]
      rwa [hsq] at hcs
    have hT_pow : ∀ k : ZMod P, (T k) ^ (2 ^ s) ≤
        (P : ℝ) ^ (2 ^ (s + 1) - (s + 1)) *
          ∑ x : ZMod P, ∑ h : Fin s → ZMod P,
            ∏ ω : Finset (Fin s), (f (x + ∑ j ∈ ω, h j) * f (x + ∑ j ∈ ω, h j + aStar * k)) :=
      fun k ↦ ih a aStar ha_ne (dg k) (df k) (hdg_bd k)
    have hsum_box : (∑ k : ZMod P, ∑ x : ZMod P, ∑ h : Fin s → ZMod P,
        ∏ ω : Finset (Fin s), (f (x + ∑ j ∈ ω, h j) * f (x + ∑ j ∈ ω, h j + aStar * k))) =
        ∑ x : ZMod P, ∑ h : Fin (s + 1) → ZMod P,
          ∏ ω : Finset (Fin (s + 1)), f (x + ∑ j ∈ ω, h j) := by
      rw [box_succ_eq s f]
      exact Fintype.sum_equiv (Equiv.mulLeft₀ aStar haStar_ne) _ _ (fun _ ↦ rfl)
    have hS_pow := pow_le_pow_left₀ (sq_nonneg S) hS2 (2 ^ s)
    rw [← pow_mul, ← pow_succ', mul_pow] at hS_pow
    have hjensen := sum_pow_two_pow_le s T
    rw [hp_card] at hjensen
    have hsumT : ∑ k : ZMod P, (T k) ^ (2 ^ s) ≤
        (P : ℝ) ^ (2 ^ (s + 1) - (s + 1)) *
          ∑ x : ZMod P, ∑ h : Fin (s + 1) → ZMod P,
            ∏ ω : Finset (Fin (s + 1)), f (x + ∑ j ∈ ω, h j) := by
      calc ∑ k : ZMod P, (T k) ^ (2 ^ s)
          ≤ ∑ k : ZMod P, ((P : ℝ) ^ (2 ^ (s + 1) - (s + 1)) *
              ∑ x : ZMod P, ∑ h : Fin s → ZMod P,
                ∏ ω : Finset (Fin s),
                  (f (x + ∑ j ∈ ω, h j) * f (x + ∑ j ∈ ω, h j + aStar * k))) :=
            Finset.sum_le_sum fun k _ ↦ hT_pow k
        _ = (P : ℝ) ^ (2 ^ (s + 1) - (s + 1)) *
              ∑ x : ZMod P, ∑ h : Fin (s + 1) → ZMod P,
                ∏ ω : Finset (Fin (s + 1)), f (x + ∑ j ∈ ω, h j) := by
            rw [← Finset.mul_sum, hsum_box]
    have hexp_total :
        (P : ℝ) ^ (2 ^ s) * (P : ℝ) ^ (2 ^ s - 1) * (P : ℝ) ^ (2 ^ (s + 1) - (s + 1)) =
        (P : ℝ) ^ (2 ^ (s + 2) - (s + 2)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      have h2 : s + 1 ≤ 2 ^ (s + 1) := Nat.lt_two_pow_self.le
      have h3 : 2 ^ (s + 2) = 2 ^ (s + 1) + 2 ^ (s + 1) := by ring
      have h4 : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by ring
      omega
    calc S ^ (2 ^ (s + 1))
        ≤ (P : ℝ) ^ (2 ^ s) * (∑ k : ZMod P, T k) ^ (2 ^ s) := hS_pow
      _ ≤ (P : ℝ) ^ (2 ^ s) * ((P : ℝ) ^ (2 ^ s - 1) * ∑ k : ZMod P, (T k) ^ (2 ^ s)) :=
          mul_le_mul_of_nonneg_left hjensen (by positivity)
      _ ≤ (P : ℝ) ^ (2 ^ s) * ((P : ℝ) ^ (2 ^ s - 1) *
            ((P : ℝ) ^ (2 ^ (s + 1) - (s + 1)) *
              ∑ x : ZMod P, ∑ h : Fin (s + 1) → ZMod P,
                ∏ ω : Finset (Fin (s + 1)), f (x + ∑ j ∈ ω, h j))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsumT (by positivity)) (by positivity)
      _ = (P : ℝ) ^ (2 ^ (s + 2) - (s + 2)) *
            ∑ x : ZMod P, ∑ h : Fin (s + 1) → ZMod P,
              ∏ ω : Finset (Fin (s + 1)), f (x + ∑ j ∈ ω, h j) := by
          rw [← mul_assoc, ← mul_assoc, hexp_total]

lemma prod_sub_prod_fin :
    ∀ (k : ℕ) (a b : Fin k → ℝ),
      (∏ i : Fin k, a i) - (∏ i : Fin k, b i) =
      ∑ m : Fin k,
        (∏ j : Fin k, if j < m then b j else if j = m then a m - b m else a j) := by
  intro k
  induction k with
  | zero => intro a b; simp
  | succ k ih =>
    intro a b
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hsplit : a 0 * (∏ i : Fin k, a i.succ) - b 0 * (∏ i : Fin k, b i.succ) =
        (a 0 - b 0) * (∏ i : Fin k, a i.succ) +
        b 0 * ((∏ i : Fin k, a i.succ) - (∏ i : Fin k, b i.succ)) := by ring
    rw [hsplit, ih (fun i ↦ a i.succ) (fun i ↦ b i.succ), Finset.mul_sum]
    congr 1
    · rw [Fin.prod_univ_succ]
      simp only [lt_self_iff_false, ↓reduceIte]
      exact congrArg ((a 0 - b 0) * ·) (Finset.prod_congr rfl fun i _ ↦ by
        have h1 : ¬ i.succ < 0 := Fin.not_lt_zero _
        have h2 : i.succ ≠ 0 := Fin.succ_ne_zero i
        simp [h1, h2])
    · apply Finset.sum_congr rfl
      intro m _
      rw [Fin.prod_univ_succ]
      have h0 : (0 : Fin (k + 1)) < m.succ := Fin.succ_pos m
      simp only [h0, ↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      simp [Fin.succ_lt_succ_iff, Fin.succ_inj]

lemma box_lower_of_ap_free {P k : ℕ} [Fact P.Prime] (hk : 4 ≤ k) (hkP : k ≤ P)
    (S : Finset (ZMod P))
    (hfree : ∀ x d : ZMod P, d ≠ 0 → ¬ (∀ i < k, x + (i : ZMod P) * d ∈ S))
    (hdens : (2 : ℝ) ≤ ((S.card : ℝ) / (P : ℝ)) ^ (k - 1) * (P : ℝ)) :
    let α : ℝ := (S.card : ℝ) / (P : ℝ)
    let δ : ℝ := α ^ k / (2 * ((k - 1 : ℕ) : ℝ))
    let f : ZMod P → ℝ := fun x ↦ (if x ∈ S then (1 : ℝ) else 0) - α
    (P : ℝ) ^ k * δ ^ (2 ^ (k - 1)) ≤
      ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
        ∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j) := by
  intro α δ f
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (Fact.out : P.Prime).pos
  have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hP_pos]
    have hle : S.card ≤ Fintype.card (ZMod P) := Finset.card_le_univ S
    rw [ZMod.card] at hle
    exact_mod_cast hle
  let ind : ZMod P → ℝ := fun x ↦ if x ∈ S then 1 else 0
  let cα : ZMod P → ℝ := fun _ ↦ α
  have hind_bd : ∀ x, |ind x| ≤ 1 := fun x ↦ by dsimp only [ind]; split_ifs <;> norm_num
  have hcα_bd : ∀ x, |cα x| ≤ 1 := fun x ↦ by
    dsimp only [cα]; rw [abs_of_nonneg hα_nn]; exact hα_le1
  have hf_sum : ∑ x : ZMod P, f x = 0 := by
    dsimp only [f, α]
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_div_cancel₀ _ hP_pos.ne']
    simp
  have hcount : (∑ x : ZMod P, ∑ d : ZMod P, ∏ i : Fin k, ind (x + (i.val : ZMod P) * d)) =
      (S.card : ℝ) := by
    have hfib : ∀ x : ZMod P,
        (∑ d : ZMod P, ∏ i : Fin k, ind (x + (i.val : ZMod P) * d)) = ind x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod P)]
      · simp only [mul_zero, add_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        dsimp only [ind]
        split_ifs
        · simp
        · exact zero_pow (by omega)
      · intro d _ hd0
        have hnot := hfree x d hd0
        push Not at hnot
        obtain ⟨i, hi, hnotmem⟩ := hnot
        refine Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩) ?_
        simp [ind, hnotmem]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hfib]
    simp [ind]
  have hconst : (∑ x : ZMod P, ∑ d : ZMod P, ∏ i : Fin k, cα (x + (i.val : ZMod P) * d)) =
      α ^ k * (P : ℝ) ^ 2 := by
    simp [cα, ZMod.card, sq]
    ring
  let T : Fin k → ℝ := fun m ↦
    ∑ x : ZMod P, ∑ d : ZMod P,
      ∏ j : Fin k, if j < m then cα (x + (j.val : ZMod P) * d)
        else if j = m then f (x + (m.val : ZMod P) * d)
        else ind (x + (j.val : ZMod P) * d)
  have htele : (S.card : ℝ) - α ^ k * (P : ℝ) ^ 2 = ∑ m : Fin k, T m := by
    rw [← hcount, ← hconst]
    simp_rw [← Finset.sum_sub_distrib]
    have hpt : ∀ x d : ZMod P,
        (∏ i : Fin k, ind (x + (i.val : ZMod P) * d)) -
          (∏ i : Fin k, cα (x + (i.val : ZMod P) * d)) =
        ∑ m : Fin k,
          ∏ j : Fin k, if j < m then cα (x + (j.val : ZMod P) * d)
            else if j = m then f (x + (m.val : ZMod P) * d)
            else ind (x + (j.val : ZMod P) * d) := fun x d ↦
      prod_sub_prod_fin k (fun i ↦ ind (x + (i.val : ZMod P) * d))
        (fun i ↦ cα (x + (i.val : ZMod P) * d))
    simp_rw [hpt]
    rw [Finset.sum_comm]
    have hswap : ∀ x : ZMod P,
        (∑ d : ZMod P, ∑ m : Fin k,
          ∏ j : Fin k, if j < m then cα (x + (j.val : ZMod P) * d)
            else if j = m then f (x + (m.val : ZMod P) * d)
            else ind (x + (j.val : ZMod P) * d)) =
        ∑ m : Fin k, ∑ d : ZMod P,
          ∏ j : Fin k, if j < m then cα (x + (j.val : ZMod P) * d)
            else if j = m then f (x + (m.val : ZMod P) * d)
            else ind (x + (j.val : ZMod P) * d) := fun _ ↦ Finset.sum_comm
    rw [Finset.sum_comm]
    simp_rw [hswap]
    rw [Finset.sum_comm]
  have hT_last : T ⟨k - 1, by omega⟩ = 0 := by
    dsimp only [T]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hprod_eq : ∀ x : ZMod P,
        (∏ j : Fin k, if j < ⟨k - 1, by omega⟩ then cα (x + (j.val : ZMod P) * d)
          else if j = ⟨k - 1, by omega⟩ then f (x + ((k - 1 : ℕ) : ZMod P) * d)
          else ind (x + (j.val : ZMod P) * d)) =
        α ^ (k - 1) * f (x + ((k - 1 : ℕ) : ZMod P) * d) := by
      intro x
      have hmem : (⟨k - 1, by omega⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
      rw [← Finset.mul_prod_erase _ _ hmem]
      simp only [lt_self_iff_false, ↓reduceIte]
      have herase : ∏ j ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k),
          (if j < ⟨k - 1, by omega⟩ then cα (x + (j.val : ZMod P) * d)
            else if j = ⟨k - 1, by omega⟩ then f (x + ((k - 1 : ℕ) : ZMod P) * d)
            else ind (x + (j.val : ZMod P) * d)) = α ^ (k - 1) := by
        have hcon : ∀ j ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k),
            (if j < ⟨k - 1, by omega⟩ then cα (x + (j.val : ZMod P) * d)
              else if j = ⟨k - 1, by omega⟩ then f (x + ((k - 1 : ℕ) : ZMod P) * d)
              else ind (x + (j.val : ZMod P) * d)) = α := by
          intro j hj
          have hne : j ≠ ⟨k - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
          have hlt : j < ⟨k - 1, by omega⟩ := by
            apply Fin.lt_def.mpr
            simp only
            have h1 := j.isLt
            have h2 : j.val ≠ k - 1 := fun hv ↦ hne (Fin.ext hv)
            omega
          simp [hlt, cα]
        rw [Finset.prod_congr rfl hcon, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [herase, mul_comm]
    simp_rw [hprod_eq, ← Finset.mul_sum]
    have hshift : ∑ x : ZMod P, f (x + ((k - 1 : ℕ) : ZMod P) * d) = ∑ x : ZMod P, f x :=
      Fintype.sum_equiv (Equiv.addRight (((k - 1 : ℕ) : ZMod P) * d)) _ _ (fun _ ↦ rfl)
    rw [hshift, hf_sum, mul_zero]
  have hsum_erase : ∑ m : Fin k, T m = ∑ m ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), T m := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k)), hT_last, zero_add]
  have hScard_eq : (S.card : ℝ) = α * (P : ℝ) := by
    dsimp only [α]; rw [div_mul_cancel₀ _ hP_pos.ne']
  have hα_big : (S.card : ℝ) ≤ α ^ k * (P : ℝ) ^ 2 / 2 := by
    have h1 : α ^ k * (P : ℝ) ^ 2 = α * (P : ℝ) * (α ^ (k - 1) * (P : ℝ)) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ]
      ring
    rw [hScard_eq, h1]
    have hαP : 0 ≤ α * (P : ℝ) := mul_nonneg hα_nn hP_pos.le
    nlinarith only [hαP, hdens]
  have hsum_abs : α ^ k * (P : ℝ) ^ 2 / 2 ≤
      ∑ m ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), |T m| := by
    have hneg : α ^ k * (P : ℝ) ^ 2 - (S.card : ℝ) =
        -(∑ m ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), T m) := by
      linarith [htele, hsum_erase]
    have hle : -(∑ m ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), T m) ≤
        ∑ m ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), |T m| := by
      calc -(∑ m ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), T m)
          ≤ |∑ m ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), T m| := neg_le_abs _
        _ ≤ ∑ m ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), |T m| := Finset.abs_sum_le_sum_abs _ _
    linarith
  have hne_er : (Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k)).Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro h
    have hv := congrArg Fin.val h
    simp only at hv
    omega
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image _ (fun m ↦ |T m|) hne_er
  have hcard_er : (Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k)).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hm_ge : (P : ℝ) ^ 2 * δ ≤ |T m| := by
    have h1 : ∑ j ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), |T j| ≤
        ((k - 1 : ℕ) : ℝ) * |T m| := by
      calc ∑ j ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), |T j|
          ≤ ∑ _j ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), |T m| :=
            Finset.sum_le_sum fun j hj ↦ hm_max j hj
        _ = ((k - 1 : ℕ) : ℝ) * |T m| := by rw [Finset.sum_const, hcard_er, nsmul_eq_mul]
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    dsimp only [δ]
    rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((k - 1 : ℕ) : ℝ))]
    nlinarith
  -- Apply gvn_unnorm to T m by reindexing the k - 1 non-m positions via Fin (k - 1)
  have hTm_pow : (T m) ^ (2 ^ (k - 1)) ≤
      (P : ℝ) ^ (2 ^ k - k) *
        ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
          ∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j) := by
    let ePos : Fin (k - 1) → Fin k := fun j ↦
      if hlt : j.val < m.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
    have hePos_ne : ∀ j : Fin (k - 1), ePos j ≠ m := by
      intro j heq
      have hv := congrArg Fin.val heq
      dsimp only [ePos] at hv
      split_ifs at hv <;> simp only at hv <;> omega
    have hePos_inj : Function.Injective ePos := by
      intro j₁ j₂ heq
      have hv := congrArg Fin.val heq
      dsimp only [ePos] at hv
      apply Fin.ext
      split_ifs at hv <;> simp only at hv <;> omega
    have hePos_range : Finset.univ.image ePos = Finset.univ.erase m := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨hePos_ne j, Finset.mem_univ _⟩
      · rw [Finset.card_image_of_injective _ hePos_inj, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    let c : Fin (k - 1) → ZMod P := fun j ↦ ((ePos j).val : ZMod P)
    let cStar : ZMod P := (m.val : ZMod P)
    have hc_ne : ∀ j : Fin (k - 1), c j ≠ cStar := by
      intro j heq
      have hm_eq := (ZMod.natCast_eq_natCast_iff' _ _ _).mp heq
      rw [Nat.mod_eq_of_lt ((ePos j).isLt.trans_le hkP),
        Nat.mod_eq_of_lt (m.isLt.trans_le hkP)] at hm_eq
      exact hePos_ne j (Fin.ext hm_eq)
    let g : Fin (k - 1) → ZMod P → ℝ := fun j ↦
      if ePos j < m then cα else ind
    have hg_bd : ∀ j x, |g j x| ≤ 1 := fun j x ↦ by
      dsimp only [g]; split_ifs
      · exact hcα_bd x
      · exact hind_bd x
    have hTm_eq : T m = ∑ x : ZMod P, ∑ d : ZMod P,
        (∏ j : Fin (k - 1), g j (x + c j * d)) * f (x + cStar * d) := by
      dsimp only [T]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro d _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
      simp only [lt_self_iff_false, ↓reduceIte]
      rw [mul_comm]
      congr 1
      rw [← hePos_range, Finset.prod_image (fun a _ b _ h ↦ hePos_inj h)]
      apply Finset.prod_congr rfl
      intro j _
      dsimp only [g, c]
      by_cases hlt : ePos j < m
      · simp [hlt]
      · simp [hlt, hePos_ne j]
    have hgvn := gvn_unnorm P (k - 1) c cStar hc_ne g f hg_bd
    rw [show (k - 1) + 1 = k by omega] at hgvn
    rwa [← hTm_eq] at hgvn
  have hTm_abs : |T m| ^ (2 ^ (k - 1)) = (T m) ^ (2 ^ (k - 1)) := by
    have hev : Even (2 ^ (k - 1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    exact hev.pow_abs (T m)
  have hpow_ge : ((P : ℝ) ^ 2 * δ) ^ (2 ^ (k - 1)) ≤ (T m) ^ (2 ^ (k - 1)) := by
    rw [← hTm_abs]
    have hδ_nn : 0 ≤ δ := div_nonneg (pow_nonneg hα_nn k) (by positivity)
    exact pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hδ_nn) hm_ge (2 ^ (k - 1))
  have hmul_eq : ((P : ℝ) ^ 2 * δ) ^ (2 ^ (k - 1)) =
      (P : ℝ) ^ (2 ^ k - k) * ((P : ℝ) ^ k * δ ^ (2 ^ (k - 1))) := by
    rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
    congr 2
    have hle : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    have h2 : 2 * 2 ^ (k - 1) = 2 ^ k := by
      rw [← pow_succ', show (k - 1) + 1 = k by omega]
    omega
  have hcomb : (P : ℝ) ^ (2 ^ k - k) * ((P : ℝ) ^ k * δ ^ (2 ^ (k - 1))) ≤
      (P : ℝ) ^ (2 ^ k - k) *
        ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
          ∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j) := by
    linarith [hpow_ge, hTm_pow, hmul_eq]
  exact le_of_mul_le_mul_left hcomb (by positivity : (0 : ℝ) < (P : ℝ) ^ (2 ^ k - k))

private noncomputable def eChar (p : ℕ) (t : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ))

lemma eChar_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    eChar p (a + b) = eChar p a * eChar p b := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold eChar
  rw [← Complex.exp_add]
  have hval : ((a + b).val : ℕ) + p * ((a.val + b.val) / p) = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) p
  set q : ℕ := (a.val + b.val) / p
  have hdiff :
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) -
        (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ)) =
      (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hvalC : (((a + b).val : ℕ) : ℂ) + (p : ℂ) * (q : ℂ) = (a.val : ℂ) + (b.val : ℂ) := by
      exact_mod_cast hval
    have hsub : (((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ) = -((p : ℂ) * (q : ℂ)) := by
      linear_combination hvalC
    calc
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) -
        (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ))
          = (2 * Real.pi * Complex.I / (p : ℂ)) * ((((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ)) := by ring
      _ = (2 * Real.pi * Complex.I / (p : ℂ)) * (-((p : ℂ) * (q : ℂ))) := by rw [hsub]
      _ = (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hp]
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-(q : ℤ), by push_cast; linear_combination hdiff⟩

lemma eChar_zero (p : ℕ) [NeZero p] : eChar p 0 = 1 := by
  unfold eChar; simp

lemma eChar_neg {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    starRingEnd ℂ (eChar p a) = eChar p (-a) := by
  have hconj : starRingEnd ℂ (eChar p a) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) := by
    unfold eChar
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
    ring
  rw [hconj]
  have hprod : eChar p (-a) * eChar p a = 1 := by
    rw [← eChar_add, neg_add_cancel, eChar_zero]
  have hprod2 : Complex.exp (-(2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) * eChar p a = 1 := by
    unfold eChar
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hne : eChar p a ≠ 0 := Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (hprod2.trans hprod.symm)

lemma sum_eChar_mul {p : ℕ} [Fact p.Prime] (y : ZMod p) :
    ∑ ξ : ZMod p, eChar p (y * ξ) = if y = 0 then (p : ℂ) else 0 := by
  split_ifs with hy
  · subst hy
    simp [eChar_zero]
  · have hshift : eChar p y * ∑ ξ : ZMod p, eChar p (y * ξ) = ∑ ξ : ZMod p, eChar p (y * ξ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ fun ξ => ?_
      rw [← eChar_add]
      congr 1
      change y + y * ξ = y * (1 + ξ)
      ring
    have hne : eChar p y ≠ 1 := by
      intro h1
      rw [eChar, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((y.val : ℕ) : ℂ) / (p : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        have : 2 * Real.pi * Complex.I * ((y.val : ℕ) : ℂ) / (p : ℂ) =
            2 * Real.pi * Complex.I * (((y.val : ℕ) : ℂ) / (p : ℂ)) := by ring
        rw [← this, hn]
        ring
      have hmul : ((y.val : ℕ) : ℂ) = (n : ℂ) * (p : ℂ) := (div_eq_iff hp_ne).mp hdiv
      have hmulR : (y.val : ℝ) = (n : ℝ) * (p : ℝ) := by exact_mod_cast hmul
      have hy0 : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy ((ZMod.val_eq_zero y).mp h))
      have hylt : y.val < p := ZMod.val_lt y
      have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith [show (0 : ℝ) < (y.val : ℝ) by exact_mod_cast hy0]
      have hn_lt : (n : ℝ) < 1 := by nlinarith [show (y.val : ℝ) < (p : ℝ) by exact_mod_cast hylt]
      have hn1 : 1 ≤ n := by
        have : (0 : ℤ) < n := by exact_mod_cast hn_pos
        omega
      have hn0 : n < 1 := by exact_mod_cast hn_lt
      omega
    have hzero : (eChar p y - 1) * ∑ ξ : ZMod p, eChar p (y * ξ) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

lemma parseval_sq {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, g x ^ 2 := by
  have hC : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, g x ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hnorm : ∀ ξ : ZMod p,
        (‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 2 =
        ∑ x : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) := by
      intro ξ
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal, eChar_neg]
      have hmul : eChar p (x * ξ) * eChar p (-(y * ξ)) = eChar p ((x - y) * ξ) := by
        rw [← eChar_add]; congr 1; ring
      calc
        (g x : ℂ) * eChar p (x * ξ) * ((g y : ℂ) * eChar p (-(y * ξ)))
            = (g x : ℂ) * (g y : ℂ) * (eChar p (x * ξ) * eChar p (-(y * ξ))) := by ring
        _ = (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) := by rw [hmul]
    simp_rw [hnorm]
    rw [Finset.sum_comm]
    have hswap : ∀ x : ZMod p,
        ∑ ξ : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) =
        ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * ∑ ξ : ZMod p, eChar p ((x - y) * ξ) := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hswap, sum_eChar_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hdiag : ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * (if x - y = 0 then (p : ℂ) else 0) =
        (p : ℂ) * (g x : ℂ) ^ 2 := by
      rw [Finset.sum_eq_single x]
      · simp; ring
      · intro y _ hyx
        have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
        rw [if_neg hne, mul_zero]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    exact hdiag
  exact_mod_cast hC

lemma parseval_fourth {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 4 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) := by
  have hC : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 4 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) : ℝ) : ℂ) := by
    push_cast
    have hnorm4 : ∀ ξ : ZMod p,
        (‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 4 =
        ∑ x : ZMod p, ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * eChar p ((x - y + u - v) * ξ) := by
      intro ξ
      have hsq : (‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 2 =
          ∑ x : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) := by
        rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, Complex.conj_ofReal, eChar_neg]
        have hmul : eChar p (x * ξ) * eChar p (-(y * ξ)) = eChar p ((x - y) * ξ) := by
          rw [← eChar_add]; congr 1; ring
        calc
          (g x : ℂ) * eChar p (x * ξ) * ((g y : ℂ) * eChar p (-(y * ξ)))
              = (g x : ℂ) * (g y : ℂ) * (eChar p (x * ξ) * eChar p (-(y * ξ))) := by ring
          _ = (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) := by rw [hmul]
      have h4 : (‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 4 =
          ((‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 2) *
          ((‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 2) := by ring
      rw [h4, hsq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hmul : eChar p ((x - y) * ξ) * eChar p ((u - v) * ξ) = eChar p ((x - y + u - v) * ξ) := by
        rw [← eChar_add]; congr 1; ring
      calc
        (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) * ((g u : ℂ) * (g v : ℂ) * eChar p ((u - v) * ξ))
            = (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) *
                (eChar p ((x - y) * ξ) * eChar p ((u - v) * ξ)) := by ring
        _ = (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * eChar p ((x - y + u - v) * ξ) := by rw [hmul]
    simp_rw [hnorm4]
    rw [Finset.sum_comm]
    have hpull : ∀ x : ZMod p,
        ∑ ξ : ZMod p, ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * eChar p ((x - y + u - v) * ξ) =
        ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * ∑ ξ : ZMod p, eChar p ((x - y + u - v) * ξ) := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hpull, sum_eChar_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    rw [← Fintype.sum_equiv (Equiv.addLeft x)
      (fun h₁ => ∑ u : ZMod p, ∑ v : ZMod p, (g x : ℂ) * (g (x + h₁) : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + u - v = 0 then (p : ℂ) else 0)
      (fun y => ∑ u : ZMod p, ∑ v : ZMod p, (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - y + u - v = 0 then (p : ℂ) else 0)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.mul_sum]
    rw [← Fintype.sum_equiv (Equiv.addLeft (x + h₁))
      (fun h₂ => ∑ v : ZMod p, (g x : ℂ) * (g (x + h₁) : ℂ) * (g (x + h₁ + h₂) : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + (x + h₁ + h₂) - v = 0 then (p : ℂ) else 0)
      (fun u => ∑ v : ZMod p, (g x : ℂ) * (g (x + h₁) : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + u - v = 0 then (p : ℂ) else 0)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Finset.sum_eq_single (x + h₂)]
    · have hz : x - (x + h₁) + (x + h₁ + h₂) - (x + h₂) = 0 := by ring
      rw [hz, if_pos rfl]
      ring
    · intro v _ hv
      have hne : x - (x + h₁) + (x + h₁ + h₂) - v ≠ 0 := by
        intro h0
        apply hv
        linear_combination -h0
      rw [if_neg hne, mul_zero]
    · intro hv; exact (hv (Finset.mem_univ _)).elim
  exact_mod_cast hC

lemma u2_le_fourier_max {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ : ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hne : (Finset.univ : Finset (ZMod p)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨ξ₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun ξ => ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2) hne
  refine ⟨ξ₀, ?_⟩
  have h4 := parseval_fourth g
  have h2 := parseval_sq g
  have hsum_g2 : ∑ x : ZMod p, g x ^ 2 ≤ (p : ℝ) := by
    calc
      ∑ x : ZMod p, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hb := hg x
        nlinarith [sq_abs (g x), abs_nonneg (g x)]
      _ = (p : ℝ) := by simp
  have hle : (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2) := by
    calc
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)
          = ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 4 := h4.symm
      _ = ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 *
            ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun ξ _ => by ring
      _ ≤ ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 *
            ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 := by
            refine Finset.sum_le_sum fun ξ _ => ?_
            exact mul_le_mul_of_nonneg_right (hmax ξ (Finset.mem_univ ξ)) (sq_nonneg _)
      _ = ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 *
            ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ = ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 * ((p : ℝ) * ∑ x : ZMod p, g x ^ 2) := by
            rw [h2]
      _ ≤ ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 * ((p : ℝ) * (p : ℝ)) := by
            gcongr
      _ = (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hle hp_pos

private noncomputable def cyclicBoxSum {p : ℕ} [Fact p.Prime] (s : ℕ) (f : ZMod p → ℝ) : ℝ :=
  ∑ x : ZMod p, ∑ h : Fin s → ZMod p, ∏ ω : Finset (Fin s), f (x + ∑ j ∈ ω, h j)

private lemma box_step {p : ℕ} [Fact p.Prime] (s : ℕ) (f : ZMod p → ℝ) :
    cyclicBoxSum (s+1) f = ∑ t : ZMod p, cyclicBoxSum s (fun x ↦ f x * f (x+t)) :=
  box_succ_eq s f

private lemma box_two {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    cyclicBoxSum 2 g = ∑ x : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
      g x * g (x+u) * g (x+v) * g (x+u+v) := by
  unfold cyclicBoxSum
  refine sum_congr rfl fun x _ ↦ ?_
  calc _ = ∑ z : ZMod p × ZMod p, g x * g (x+z.1) * g (x+z.2) * g (x+z.1+z.2) := by
             apply Fintype.sum_equiv (finTwoArrowEquiv (ZMod p))
             intro h
             change _ = g x * g (x + h 0) * g (x + h 1) * g (x + h 0 + h 1)
             have hu : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0,1}} := by decide
             rw [hu, prod_insert (by decide), prod_insert (by decide), prod_insert (by decide), prod_singleton]
             simp [add_assoc, mul_assoc]
       _ = _ := Fintype.sum_prod_type _

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R1_H1_R1.H1 := by
  classical
  intro N S hN hS hfree hd
  obtain ⟨P, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  let : Fact P.Prime := ⟨hp⟩
  let E := S.image (fun n : ℕ ↦ (n : ZMod P))
  have h5 : 5 ≤ P := by omega
  have h4 : P ≤ 4 * N := by omega
  have hinj : Set.InjOn (fun n : ℕ ↦ (n : ZMod P)) (S : Set ℕ) := by
    intro a ha b hb heq
    have haN := (Finset.mem_Icc.mp (hS ha)).2
    have hbN := (Finset.mem_Icc.mp (hS hb)).2
    have hm := (ZMod.natCast_eq_natCast_iff' a b P).mp heq
    rwa [Nat.mod_eq_of_lt (by omega : a < P), Nat.mod_eq_of_lt (by omega : b < P)] at hm
  have hc : E.card = S.card := Finset.card_image_of_injOn hinj
  have hf : ∀ a d : ZMod P, d ≠ 0 → ¬ (∀ i : ℕ, i < 5 → a + (i : ZMod P) * d ∈ E) :=
    no_wrap_k_ap (by decide) hlo hS hfree
  have hd' : 2 ≤ ((E.card : ℝ) / P) ^ 4 * P := by
    apply hd.trans
    apply mul_le_mul
    · apply pow_le_pow_left₀ (by positivity)
      rw [hc]
      exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hp.pos) (by exact_mod_cast h4)
    · exact_mod_cast hlo.le
    · positivity
    · positivity
  let α := (E.card : ℝ) / P
  let f : ZMod P → ℝ := fun x ↦ (if x ∈ E then (1 : ℝ) else 0) - α
  have hbox : (P : ℝ)^5 * (α^5/8)^16 ≤ cyclicBoxSum 4 f := by
    convert box_lower_of_ap_free (k := 5) (by decide) h5 E hf hd' using 1 <;> norm_num [cyclicBoxSum, f, α]
  have hP : (0 : ℝ) < P := by exact_mod_cast hp.pos
  have hα : α ≤ 1 := by
    apply (div_le_one hP).mpr
    exact_mod_cast (show E.card ≤ P by simpa [ZMod.card] using card_le_univ E)
  have hα0 : 0 ≤ α := by dsimp [α]; positivity
  have hbound (x : ZMod P) : |f x| ≤ 1 := by
    dsimp [f]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  let g (u v x : ZMod P) := f x * f (x+u) * f (x+v) * f (x+u+v)
  have hg (u v x : ZMod P) : |g u v x| ≤ 1 := by
    dsimp [g]; simp only [abs_mul]
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hbound _) (abs_nonneg _) (hbound _))
      (abs_nonneg _) (hbound _)) (abs_nonneg _) (hbound _)
  choose ξ hξ using fun u v ↦ u2_le_fourier_max (g u v) (hg u v)
  refine ⟨P, inferInstance, ξ, h5, hlo, h4, hc, (fun ⟨a,d,hd,h⟩ ↦ hf a d hd h), ?_⟩
  have hsplit : cyclicBoxSum 4 f = ∑ u : ZMod P, ∑ v : ZMod P, cyclicBoxSum 2 (g u v) := by
    rw [box_step 3]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [box_step 2]
    refine sum_congr rfl fun v _ ↦ ?_
    congr 1
    funext x
    dsimp [g]
    rw [add_right_comm x v u]
    ring
  rw [hsplit] at hbox
  have htotal := hbox.trans (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
    (box_two (g u v)).le.trans (hξ u v))
  simp_rw [← Finset.mul_sum] at htotal
  rw [show (P : ℝ)^5 = P * (P : ℝ)^4 by ring, mul_assoc] at htotal
  exact le_of_mul_le_mul_left htotal hP
