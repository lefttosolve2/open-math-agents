import OMAReductions.R_Erdos774_erdos_774_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Pi
import Mathlib.Tactic

namespace OMA.Erdos774H1
open Finset
open scoped BigOperators Classical

def InSpan (l : ℕ) (A : Finset ℕ) (x : ℕ) : Prop :=
  ∃ X Y : Finset ℕ, X ⊆ A ∧ Y ⊆ A ∧ Disjoint X Y ∧ X.card + Y.card ≤ l ∧ x + ∑ a ∈ X, a = ∑ b ∈ Y, b

def IsRDis (r : ℕ) (B : Finset ℕ) : Prop :=
  ∀ T ⊆ B, T.card ≤ r → Set.IsDissociated (↑T : Set ℕ)

private lemma inSpan_mono {l : ℕ} {A₁ A₂ : Finset ℕ} {x : ℕ} (hsub : A₁ ⊆ A₂) : InSpan l A₁ x → InSpan l A₂ x
  | ⟨X, Y, hX, hY, hd, hc, he⟩ => ⟨X, Y, hX.trans hsub, hY.trans hsub, hd, hc, he⟩

private lemma card_l1_ball_le (A : Finset ℕ) (M : ℕ) (q : ℝ) (hq : 0 < q) :
    (((Fintype.piFinset fun _ : A => Icc (-(M : ℤ)) M).filter fun c => ∑ a : A, (c a).natAbs ≤ M).card : ℝ) ≤
      (1 + q) ^ M * (2 * (1 + q) / q) ^ A.card := by
  set I : Finset ℤ := Icc (-(M : ℤ)) M; set t : ℝ := (1 + q)⁻¹
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := inv_lt_one_iff₀.2 (Or.inr (by linarith))
  have h1q : 0 < 1 + q := by linarith
  have hgeom : ∑ k ∈ I, t ^ k.natAbs ≤ 2 * (1 + q) / q := by
    have hg : ∑ j ∈ range (M + 1), t ^ j ≤ (1 - t)⁻¹ := by
      have := geom_sum_mul t (M + 1); rw [← one_div, le_div_iff₀ (sub_pos.2 ht1)]; linarith [pow_nonneg ht0 (M + 1)]
    let P := (range (M + 1)).image fun j : ℕ => (j : ℤ)
    let N := (range (M + 1)).image fun j : ℕ => -(j : ℤ)
    have hsub : I ⊆ P ∪ N := fun k hk => by
      rw [mem_Icc] at hk; rw [mem_union, mem_image, mem_image]
      by_cases h : 0 ≤ k
      · exact Or.inl ⟨k.natAbs, mem_range.2 (by omega), Int.natAbs_of_nonneg h⟩
      · exact Or.inr ⟨k.natAbs, mem_range.2 (by omega), by omega⟩
    have h1 : ∑ k ∈ I, t ^ k.natAbs ≤ ∑ k ∈ P ∪ N, t ^ k.natAbs := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg ht0 _
    have h2 := sum_union_inter (s₁ := P) (s₂ := N) (f := fun k : ℤ => t ^ k.natAbs)
    have h3 : 0 ≤ ∑ k ∈ P ∩ N, t ^ k.natAbs := sum_nonneg fun _ _ => pow_nonneg ht0 _
    have hp : ∑ k ∈ P, t ^ k.natAbs = ∑ j ∈ range (M + 1), t ^ j := by rw [sum_image fun _ _ _ _ h => by exact_mod_cast h]; simp
    have hn : ∑ k ∈ N, t ^ k.natAbs = ∑ j ∈ range (M + 1), t ^ j := by rw [sum_image fun _ _ _ _ h => by omega]; simp
    have hi : (1 - t)⁻¹ = (1 + q) / q := by rw [show 1 - t = q / (1 + q) by dsimp [t]; field_simp; ring, inv_div]
    linarith [show 2 * ((1 + q) / q) = 2 * (1 + q) / q by ring]
  set Box := Fintype.piFinset fun _ : A => I; set Ball := Box.filter fun c => ∑ a : A, (c a).natAbs ≤ M
  have h1 : (Ball.card : ℝ) ≤ (1 + q) ^ M * ∑ c ∈ Box, ∏ a : A, t ^ (c a).natAbs := by
    calc (Ball.card : ℝ) = ∑ _c ∈ Ball, (1 : ℝ) := by simp
      _ ≤ ∑ c ∈ Ball, (1 + q) ^ M * ∏ a : A, t ^ (c a).natAbs := sum_le_sum fun c hc => by
          rw [prod_pow_eq_pow_sum]
          calc (1 : ℝ) = (1 + q) ^ M * t ^ M := by rw [← mul_pow, mul_inv_cancel₀ h1q.ne', one_pow]
            _ ≤ (1 + q) ^ M * t ^ ∑ a : A, (c a).natAbs := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht0 ht1.le (mem_filter.1 hc).2) (pow_nonneg h1q.le M)
      _ = (1 + q) ^ M * ∑ c ∈ Ball, ∏ a : A, t ^ (c a).natAbs := (mul_sum ..).symm
      _ ≤ (1 + q) ^ M * ∑ c ∈ Box, ∏ a : A, t ^ (c a).natAbs := mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => prod_nonneg fun _ _ => pow_nonneg ht0 _) (pow_nonneg h1q.le M)
  rw [(prod_univ_sum (t := fun _ : A => I) (f := fun (_ : A) (k : ℤ) => t ^ k.natAbs)).symm, prod_const, card_univ, Fintype.card_coe] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg ht0 _) hgeom A.card) (pow_nonneg h1q.le M))

private lemma sum_coe_ite {α : Type*} [AddCommMonoid α] {A W : Finset ℕ} (hWA : W ⊆ A) (f : ℕ → α) :
    ∑ a : A, (if a.1 ∈ W then f a.1 else 0) = ∑ b ∈ W, f b := by
  rw [← sum_filter]; exact sum_bij (fun a _ => a.1) (fun _ ha => (mem_filter.1 ha).2) (fun _ _ _ _ h => Subtype.ext h)
    (fun b hb => ⟨⟨b, hWA hb⟩, mem_filter.2 ⟨mem_univ _, hb⟩, rfl⟩) fun _ _ => rfl

private lemma inSpan_filter_card_le (l : ℕ) (hl : 1 ≤ l) (δ : ℝ) (hδ : 0 < δ) (F : Finset ℕ)
    (hextract : ∀ B ⊆ F, ∃ S ⊆ B, Set.IsDissociated (↑S : Set ℕ) ∧ (S.card : ℝ) ≥ δ * B.card) (A : Finset ℕ) :
    ((F.filter (InSpan l A)).card : ℝ) ≤ (2 * (8 * l + 2) : ℝ) / δ * (A.card : ℝ) := by
  obtain ⟨S, hSB, hSdis, hScard⟩ := hextract (F.filter (InSpan l A)) (filter_subset _ _)
  have hS : S.card ≤ 2 * (8 * l + 2) * A.card := by
    choose X Y hXA hYA hdis hcard heq using fun x : S => (mem_filter.1 (hSB x.2)).2
    set M := l * S.card
    let X' (x : ℕ) : Finset ℕ := if h : x ∈ S then X ⟨x, h⟩ else ∅
    let Y' (x : ℕ) : Finset ℕ := if h : x ∈ S then Y ⟨x, h⟩ else ∅
    let coeff (U : Finset ℕ) (a : A) : ℤ := ((U.filter fun x => a.1 ∈ Y' x).card : ℤ) - ((U.filter fun x => a.1 ∈ X' x).card : ℤ)
    have hsum_eq (U : Finset ℕ) (hU : U ∈ S.powerset) : ∑ a : A, coeff U a * (a.1 : ℤ) = ∑ x ∈ U, (x : ℤ) := by
      have hlin (a : A) : coeff U a * (a.1 : ℤ) = ∑ x ∈ U, ((if a.1 ∈ Y' x then (a.1 : ℤ) else 0) - if a.1 ∈ X' x then (a.1 : ℤ) else 0) := by
        simp only [coeff, sum_sub_distrib, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]; ring
      simp_rw [hlin]; rw [sum_comm]; refine sum_congr rfl fun x hx => ?_
      have hxS : x ∈ S := mem_powerset.1 hU hx
      rw [sum_sub_distrib, show (∑ a : A, if a.1 ∈ Y' x then (a.1 : ℤ) else 0) = ∑ b ∈ Y ⟨x, hxS⟩, (b : ℤ) by simp only [Y', hxS, ↓reduceDIte]; exact sum_coe_ite (hYA _) _,
        show (∑ a : A, if a.1 ∈ X' x then (a.1 : ℤ) else 0) = ∑ a ∈ X ⟨x, hxS⟩, (a : ℤ) by simp only [X', hxS, ↓reduceDIte]; exact sum_coe_ite (hXA _) _]
      have : (x : ℤ) + ∑ a ∈ X ⟨x, hxS⟩, (a : ℤ) = ∑ b ∈ Y ⟨x, hxS⟩, (b : ℤ) := by
        simpa [Nat.cast_add, Nat.cast_sum] using congrArg (Nat.cast (R := ℤ)) (heq ⟨x, hxS⟩)
      linarith
    have hl1 (U : Finset ℕ) (hU : U ∈ S.powerset) : ∑ a : A, (coeff U a).natAbs ≤ M := by
      calc ∑ a : A, (coeff U a).natAbs
          ≤ ∑ a : A, ((U.filter fun x => a.1 ∈ Y' x).card + (U.filter fun x => a.1 ∈ X' x).card) := sum_le_sum fun a _ => by dsimp [coeff]; omega
        _ = ∑ x ∈ U, ∑ a : A, ((if a.1 ∈ Y' x then (1 : ℕ) else 0) + if a.1 ∈ X' x then 1 else 0) := by
            rw [sum_comm]; exact sum_congr rfl fun _ _ => by simp only [sum_add_distrib, sum_boole, Nat.cast_id]
        _ ≤ ∑ _x ∈ U, l := sum_le_sum fun x hx => by
            have hxS : x ∈ S := mem_powerset.1 hU hx
            rw [sum_add_distrib, show (∑ a : A, if a.1 ∈ Y' x then (1 : ℕ) else 0) = (Y ⟨x, hxS⟩).card by simp only [Y', hxS, ↓reduceDIte]; simpa using sum_coe_ite (hYA _) fun _ => (1 : ℕ),
              show (∑ a : A, if a.1 ∈ X' x then (1 : ℕ) else 0) = (X ⟨x, hxS⟩).card by simp only [X', hxS, ↓reduceDIte]; simpa using sum_coe_ite (hXA _) fun _ => (1 : ℕ)]
            have := hcard ⟨x, hxS⟩; omega
        _ ≤ M := by simp only [sum_const, smul_eq_mul]; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left l (card_le_card (mem_powerset.1 hU))
    set Ball := (Fintype.piFinset fun _ : A => Icc (-(M : ℤ)) M).filter fun c => ∑ a : A, (c a).natAbs ≤ M
    have hcard_le : (2 ^ S.card : ℝ) ≤ (Ball.card : ℝ) := by
      have hc : S.powerset.card ≤ Ball.card := card_le_card_of_injOn coeff
        (fun U hU => mem_coe.2 (mem_filter.2 ⟨Fintype.mem_piFinset.2 fun a => mem_Icc.2 (by
          have := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)).trans (hl1 U (mem_coe.1 hU)); omega), hl1 U (mem_coe.1 hU)⟩))
        (fun U₁ hU₁ U₂ hU₂ he => hSdis (coe_subset.2 (mem_powerset.1 (mem_coe.1 hU₁))) (coe_subset.2 (mem_powerset.1 (mem_coe.1 hU₂)))
          (show ∑ x ∈ U₁, x = ∑ x ∈ U₂, x by rw [← Nat.cast_inj (R := ℤ)]; simpa [Nat.cast_sum] using (hsum_eq U₁ (mem_coe.1 hU₁)).symm.trans (he ▸ hsum_eq U₂ (mem_coe.1 hU₂))))
      rw [card_powerset] at hc; exact_mod_cast hc
    set q : ℝ := (4 * (l : ℝ))⁻¹
    have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
    have hball := card_l1_ball_le A M q (by positivity)
    rw [show 2 * (1 + q) / q = (8 * l + 2 : ℕ) by dsimp [q]; push_cast; field_simp; ring] at hball
    have hpow : (1 + q) ^ M ≤ Real.exp ((S.card : ℝ) / 4) := by
      calc (1 + q) ^ M ≤ (Real.exp q) ^ M := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp q]) M
        _ = Real.exp ((S.card : ℝ) / 4) := by rw [← Real.exp_nat_mul]; congr 1; dsimp [M, q]; push_cast; field_simp
    have hmain : (2 : ℝ) ^ S.card ≤ Real.exp ((S.card : ℝ) / 4) * ((8 * l + 2 : ℕ) : ℝ) ^ A.card :=
      (hcard_le.trans hball).trans (mul_le_mul_of_nonneg_right hpow (by positivity))
    have h4 := pow_le_pow_left₀ (by positivity) hmain 4; rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm S.card 4, Nat.mul_comm A.card 4] at h4
    have hexp4 : (Real.exp ((S.card : ℝ) / 4)) ^ 4 ≤ (2 : ℝ) ^ (2 * S.card) := by
      rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * ((S.card : ℝ) / 4) = (S.card : ℝ) * 1 by norm_num; ring, Real.exp_nat_mul,
        show (2 : ℝ) ^ (2 * S.card) = (4 : ℝ) ^ S.card by rw [pow_mul]; norm_num]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) S.card
    have hcancel : (2 : ℝ) ^ (2 * S.card) ≤ ((8 * l + 2 : ℕ) : ℝ) ^ (4 * A.card) :=
      le_of_mul_le_mul_left ((show (2 : ℝ) ^ (2 * S.card) * (2 : ℝ) ^ (2 * S.card) = (2 : ℝ) ^ (4 * S.card) by rw [← pow_add]; congr 1; omega).symm ▸
        h4.trans (mul_le_mul_of_nonneg_right hexp4 (by positivity))) (by positivity)
    have hchain : 2 ^ (2 * S.card) ≤ 2 ^ ((8 * l + 2) * (4 * A.card)) :=
      (show 2 ^ (2 * S.card) ≤ (8 * l + 2) ^ (4 * A.card) by exact_mod_cast hcancel).trans
        ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans_eq (pow_mul ..).symm)
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hchain
    have hrhs : (8 * l + 2) * (4 * A.card) = 2 * (2 * (8 * l + 2) * A.card) := by ring
    omega
  have : (S.card : ℝ) ≤ (2 * (8 * l + 2) : ℝ) * (A.card : ℝ) := by exact_mod_cast hS
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith

private lemma avoid_count_le (D : ℕ) (hD : 0 < D) (l : ℕ) :
    ∀ (m : ℕ) (U : Finset ℕ) (P : Fin m → Finset ℕ), (∀ j, P j ⊆ U) → (∀ j, (P j).card ≤ l) →
      Pairwise (fun i j => Disjoint (P i) (P j)) →
      ((univ.filter fun f : U → Fin D => ∀ j : Fin m, ∃ x : U, x.1 ∈ P j ∧ f x ≠ ⟨0, hD⟩).card : ℝ) ≤
        (1 - (1 : ℝ) / (D : ℝ) ^ l) ^ m * (D : ℝ) ^ U.card
  | 0, U, _, _, _, _ => by
      rw [filter_true_of_mem fun _ _ j => Fin.elim0 j, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; simp
  | m + 1, U, P, hPU, hPl, hPdis => by
      set P₀ := P 0; set U' := U \ P₀; have hP₀U := hPU 0
      let e : (U → Fin D) ≃ (P₀ → Fin D) × (U' → Fin D) :=
        { toFun := fun f => (fun x => f ⟨x.1, hP₀U x.2⟩, fun y => f ⟨y.1, (mem_sdiff.1 y.2).1⟩)
          invFun := fun p x => if h : x.1 ∈ P₀ then p.1 ⟨x.1, h⟩ else p.2 ⟨x.1, mem_sdiff.2 ⟨x.2, h⟩⟩
          left_inv := fun f => funext fun x => by by_cases h : x.1 ∈ P₀ <;> simp [h]
          right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun ⟨_, hx⟩ => by simp [hx]) (funext fun ⟨_, hy⟩ => by simp [(mem_sdiff.1 hy).2]) }
      set S₁ := univ.filter fun g : P₀ → Fin D => ∃ x : P₀, g x ≠ ⟨0, hD⟩
      set S₂ := univ.filter fun g : U' → Fin D => ∀ j : Fin m, ∃ y : U', y.1 ∈ P j.succ ∧ g y ≠ ⟨0, hD⟩
      have hsub' (j : Fin m) : P j.succ ⊆ U' := fun _ hy => mem_sdiff.2 ⟨hPU j.succ hy, disjoint_right.1 (hPdis (Fin.succ_ne_zero j).symm) hy⟩
      have hceq : (univ.filter fun f : U → Fin D => ∀ j : Fin (m + 1), ∃ x : U, x.1 ∈ P j ∧ f x ≠ ⟨0, hD⟩).card = S₁.card * S₂.card := by
        rw [← card_product]; refine card_bij (fun f _ => e f) (fun f hf => ?_) (fun _ _ _ _ h => e.injective h) fun p hp => ?_
        · have hc := (mem_filter.1 hf).2
          exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, let ⟨x, hx, hfx⟩ := hc 0; ⟨⟨x.1, hx⟩, hfx⟩⟩,
            mem_filter.2 ⟨mem_univ _, fun j => let ⟨x, hx, hfx⟩ := hc j.succ; ⟨⟨x.1, hsub' j hx⟩, hx, hfx⟩⟩⟩
        · rw [mem_product] at hp; refine ⟨e.symm p, mem_filter.2 ⟨mem_univ _, Fin.cases ?_ fun j' => ?_⟩, e.apply_symm_apply p⟩
          · obtain ⟨x, hgx⟩ := (mem_filter.1 hp.1).2; exact ⟨⟨x.1, hP₀U x.2⟩, x.2, by simpa [e, x.2] using hgx⟩
          · obtain ⟨y, hyP, hgy⟩ := (mem_filter.1 hp.2).2 j'; exact ⟨⟨y.1, (mem_sdiff.1 y.2).1⟩, hyP, by simpa [e, (mem_sdiff.1 y.2).2] using hgy⟩
      have hS₁ : (S₁.card : ℝ) ≤ (1 - (1 : ℝ) / (D : ℝ) ^ l) * (D : ℝ) ^ P₀.card := by
        have hc : S₁.card = D ^ P₀.card - 1 := by
          rw [show S₁ = univ.erase (fun _ : P₀ => ⟨0, hD⟩) by
            ext g; simp only [S₁, mem_filter, mem_univ, true_and, mem_erase, ne_eq, and_true]
            exact ⟨fun ⟨x, hx⟩ h => hx (congrFun h x), fun hg => by by_contra h; push Not at h; exact hg (funext h)⟩,
            card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        rw [hc, Nat.cast_sub (Nat.one_le_pow _ _ hD), Nat.cast_pow, Nat.cast_one]
        have hdiv : (D : ℝ) ^ P₀.card / (D : ℝ) ^ l ≤ 1 := (div_le_one (by positivity)).2 (pow_le_pow_right₀ (by exact_mod_cast hD) (hPl 0))
        nlinarith [show (1 - (1 : ℝ) / (D : ℝ) ^ l) * (D : ℝ) ^ P₀.card = (D : ℝ) ^ P₀.card - (D : ℝ) ^ P₀.card / (D : ℝ) ^ l by ring]
      have hIH := avoid_count_le D hD l m U' (fun j => P j.succ) hsub' (fun j => hPl j.succ) fun _ _ h => hPdis fun e => h (Fin.succ_injective _ e)
      have h1nn : 0 ≤ 1 - (1 : ℝ) / (D : ℝ) ^ l := sub_nonneg.2 ((div_le_one (by positivity)).2 (one_le_pow₀ (by exact_mod_cast hD)))
      rw [hceq, Nat.cast_mul]
      calc (S₁.card : ℝ) * S₂.card ≤ ((1 - (1 : ℝ) / (D : ℝ) ^ l) * (D : ℝ) ^ P₀.card) * ((1 - (1 : ℝ) / (D : ℝ) ^ l) ^ m * (D : ℝ) ^ U'.card) :=
              mul_le_mul hS₁ hIH (Nat.cast_nonneg _) (mul_nonneg h1nn (by positivity))
        _ = (1 - (1 : ℝ) / (D : ℝ) ^ l) ^ (m + 1) * (D : ℝ) ^ (P₀.card + U'.card) := by rw [pow_succ', pow_add]; ring
        _ = (1 - (1 : ℝ) / (D : ℝ) ^ l) ^ (m + 1) * (D : ℝ) ^ U.card := by rw [card_sdiff_of_subset hP₀U, Nat.add_sub_of_le (card_le_card hP₀U)]

private lemma bourgain_averaging (Λ : Finset ℕ) (D l K : ℕ) (hD : 0 < D) (C : ℝ)
    (hbound : ∀ A' ⊆ Λ, ((Λ.filter (InSpan l A')).card : ℝ) ≤ C * (A'.card : ℝ))
    (hwit : ∀ γ ∈ Λ, ∃ P : Fin K → Finset ℕ, (∀ j, P j ⊆ Λ) ∧ (∀ j, (P j).card ≤ l) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧ ∀ j, InSpan l (P j) γ) :
    (1 - (1 - (1 : ℝ) / (D : ℝ) ^ l) ^ K) * (Λ.card : ℝ) ≤ (C / (D : ℝ)) * (Λ.card : ℝ) := by
  let sub (f : Λ → Fin D) : Finset ℕ := (univ.filter fun x : Λ => f x = ⟨0, hD⟩).map ⟨Subtype.val, Subtype.val_injective⟩
  have hfib : D * ∑ f : Λ → Fin D, (sub f).card = Λ.card * D ^ Λ.card := by
    simp only [sub, card_map, card_filter]; rw [sum_comm, mul_sum]
    have he (x : Λ) : D * (univ.filter fun f : Λ → Fin D => f x = ⟨0, hD⟩).card = D ^ Λ.card := by
      let e : (Λ → Fin D) ≃ Fin D × ({y : Λ // y ≠ x} → Fin D) :=
        { toFun := fun f => (f x, fun y => f y.1)
          invFun := fun p y => if h : y = x then p.1 else p.2 ⟨y, h⟩
          left_inv := fun f => funext fun y => by by_cases h : y = x <;> simp [h]
          right_inv := fun ⟨_, _⟩ => Prod.ext (by simp) (funext fun ⟨_, hy⟩ => by simp [hy]) }
      rw [← Fintype.card_subtype, Fintype.card_congr (show {f : Λ → Fin D // f x = ⟨0, hD⟩} ≃ ({y : Λ // y ≠ x} → Fin D) from
        { toFun := fun f y => f.1 y.1, invFun := fun g => ⟨fun y => if h : y = x then ⟨0, hD⟩ else g ⟨y, h⟩, by simp⟩
          left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun y => by by_cases h : y = x; subst h; simp [hf]; simp [h])
          right_inv := fun _ => funext fun ⟨_, hy⟩ => by simp [hy] })]
      have hp := Fintype.card_congr e; rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hp; exact hp.symm
    simp only [card_filter] at he; simp only [he, sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
  have hRHS : C * ∑ f : Λ → Fin D, ((sub f).card : ℝ) = (C / (D : ℝ)) * (Λ.card : ℝ) * (D : ℝ) ^ Λ.card := by
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have h1 : (D : ℝ) * ∑ f : Λ → Fin D, ((sub f).card : ℝ) = (Λ.card : ℝ) * (D : ℝ) ^ Λ.card := by exact_mod_cast hfib
    rw [eq_div_of_mul_eq hD'.ne' (by linarith : (∑ f : Λ → Fin D, ((sub f).card : ℝ)) * D = (Λ.card : ℝ) * (D : ℝ) ^ Λ.card)]; ring
  have hsum : (∑ f : Λ → Fin D, ((Λ.filter fun γ => InSpan l (sub f) γ).card : ℝ)) ≤ C * ∑ f : Λ → Fin D, ((sub f).card : ℝ) := by
    rw [mul_sum]; exact sum_le_sum fun f _ => hbound (sub f) fun _ hx => let ⟨y, _, e⟩ := mem_map.1 hx; e ▸ y.2
  have hLHS : (1 - (1 - (1 : ℝ) / (D : ℝ) ^ l) ^ K) * (Λ.card : ℝ) * (D : ℝ) ^ Λ.card ≤
      ∑ f : Λ → Fin D, ((Λ.filter fun γ => InSpan l (sub f) γ).card : ℝ) := by
    rw [show (∑ f : Λ → Fin D, ((Λ.filter fun γ => InSpan l (sub f) γ).card : ℝ)) =
        ∑ γ ∈ Λ, ((univ.filter fun f : Λ → Fin D => InSpan l (sub f) γ).card : ℝ) by norm_cast; simp only [card_filter]; exact sum_comm,
      show (1 - (1 - (1 : ℝ) / (D : ℝ) ^ l) ^ K) * (Λ.card : ℝ) * (D : ℝ) ^ Λ.card =
        ∑ _γ ∈ Λ, (1 - (1 - (1 : ℝ) / (D : ℝ) ^ l) ^ K) * (D : ℝ) ^ Λ.card by rw [sum_const, nsmul_eq_mul]; ring]
    refine sum_le_sum fun γ hγ => ?_
    obtain ⟨P, hPsub, hPl, hPdis, hPspan⟩ := hwit γ hγ
    set Good := univ.filter fun f : Λ → Fin D => InSpan l (sub f) γ
    set Bad := univ.filter fun f : Λ → Fin D => ∀ j : Fin K, ∃ x : Λ, x.1 ∈ P j ∧ f x ≠ ⟨0, hD⟩
    have htot : (D : ℝ) ^ Λ.card ≤ (Good.card : ℝ) + (Bad.card : ℝ) := by
      have hu : (univ : Finset (Λ → Fin D)) ⊆ Good ∪ Bad := fun f _ => by
        by_cases hg : f ∈ Good
        · exact mem_union_left _ hg
        · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, fun j => ?_⟩)
          by_contra h; push Not at h
          exact hg (mem_filter.2 ⟨mem_univ _, inSpan_mono (fun x hx => mem_map.2 ⟨⟨x, hPsub j hx⟩, mem_filter.2 ⟨mem_univ _, h ⟨x, hPsub j hx⟩ hx⟩, rfl⟩) (hPspan j)⟩)
      have hn : Fintype.card (Λ → Fin D) ≤ Good.card + Bad.card := (card_le_card hu).trans (card_union_le ..)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hn; exact_mod_cast hn
    linarith [avoid_count_le D hD l K Λ P hPsub hPl hPdis]
  exact le_of_mul_le_mul_right ((hLHS.trans hsum).trans_eq hRHS) (by positivity)

private lemma exists_inSpan_of_not_isRDis {r : ℕ} (hr : 1 ≤ r) {B : Finset ℕ} {γ : ℕ} (hB : IsRDis r B) (hnot : ¬ IsRDis r (insert γ B)) :
    ∃ π : Finset ℕ, π ⊆ B ∧ π.card ≤ r - 1 ∧ InSpan (r - 1) π γ := by
  unfold IsRDis at hnot; push Not at hnot; obtain ⟨T, hTsub, hTcard, hTnot⟩ := hnot
  unfold Set.IsDissociated Set.InjOn at hTnot; push Not at hTnot; obtain ⟨U, hUT, V, hVT, hsum, hne⟩ := hTnot
  set U' := U \ V; set V' := V \ U
  have hdis : Disjoint U' V' := disjoint_left.2 fun _ h1 h2 => (mem_sdiff.1 h1).2 (mem_sdiff.1 h2).1
  have hU'T : U' ⊆ T := sdiff_subset.trans (coe_subset.1 hUT); have hV'T : V' ⊆ T := sdiff_subset.trans (coe_subset.1 hVT)
  have hne' : U' ≠ V' := fun he => by
    have hU'e : U' = ∅ := eq_empty_iff_forall_notMem.2 fun _ hx => disjoint_left.1 hdis hx (he ▸ hx)
    exact hne (Subset.antisymm (sdiff_eq_empty_iff_subset.1 hU'e) (sdiff_eq_empty_iff_subset.1 (he.symm.trans hU'e)))
  have hsum' : ∑ u ∈ U', u = ∑ v ∈ V', v := by
    have h1 : (∑ u ∈ U', u) + ∑ u ∈ U ∩ V, u = ∑ u ∈ U, u := by rw [← sum_union (disjoint_sdiff_inter U V), sdiff_union_inter]
    have h2 : (∑ v ∈ V', v) + ∑ v ∈ V ∩ U, v = ∑ v ∈ V, v := by rw [← sum_union (disjoint_sdiff_inter V U), sdiff_union_inter]
    rw [inter_comm] at h2; omega
  have hcard_uv : U'.card + V'.card ≤ r := by rw [← card_union_of_disjoint hdis]; exact (card_le_card (union_subset hU'T hV'T)).trans hTcard
  have hγ : γ ∈ U' ∨ γ ∈ V' := by
    by_contra hno; push Not at hno
    have hsubB : U' ∪ V' ⊆ B := fun x hx => (mem_insert.1 (hTsub (union_subset hU'T hV'T hx))).resolve_left fun e => (mem_union.1 hx).elim (fun h => hno.1 (e ▸ h)) fun h => hno.2 (e ▸ h)
    exact hne' (hB (U' ∪ V') hsubB ((card_le_card (union_subset hU'T hV'T)).trans hTcard) (coe_subset.2 subset_union_left) (coe_subset.2 subset_union_right) hsum')
  have hbuild (A₁ A₂ : Finset ℕ) (hd : Disjoint A₁ A₂) (h1 : A₁ ⊆ insert γ B) (h2 : A₂ ⊆ insert γ B) (hc : A₁.card + A₂.card ≤ r) (hs : ∑ a ∈ A₁, a = ∑ b ∈ A₂, b) (hg : γ ∈ A₁) :
      ∃ π : Finset ℕ, π ⊆ B ∧ π.card ≤ r - 1 ∧ InSpan (r - 1) π γ := by
    set X := A₁.erase γ; have hdXY : Disjoint X A₂ := hd.mono_left (erase_subset _ _)
    have hcXY : X.card + A₂.card ≤ r - 1 := by have : X.card + 1 = A₁.card := card_erase_add_one hg; omega
    exact ⟨X ∪ A₂, union_subset (fun _ hx => (mem_insert.1 (h1 (mem_of_mem_erase hx))).resolve_left (mem_erase.1 hx).1)
      (fun _ hy => (mem_insert.1 (h2 hy)).resolve_left fun h => disjoint_left.1 hd hg (h ▸ hy)),
      by rw [card_union_of_disjoint hdXY]; exact hcXY,
      ⟨X, A₂, subset_union_left, subset_union_right, hdXY, hcXY, by rw [add_sum_erase A₁ (fun a => a) hg]; exact hs⟩⟩
  exact hγ.elim (hbuild U' V' hdis (hU'T.trans hTsub) (hV'T.trans hTsub) hcard_uv hsum')
    (hbuild V' U' hdis.symm (hV'T.trans hTsub) (hU'T.trans hTsub) (by omega) hsum'.symm)

private lemma exists_k_partition (F : Finset ℕ) (r l D K : ℕ) (hr : 3 ≤ r) (hl : l = r - 1) (hD : 0 < D) (C : ℝ)
    (hbound : ∀ A' ⊆ F, ((F.filter (InSpan l A')).card : ℝ) ≤ C * (A'.card : ℝ))
    (hstrict : C / (D : ℝ) < 1 - (1 - (1 : ℝ) / (D : ℝ) ^ l) ^ K) :
    ∀ n Λ, Λ ⊆ F → Λ.card = n → ∃ B : Fin K → Finset ℕ, (∀ i, B i ⊆ Λ) ∧ (∀ x ∈ Λ, ∃ i, x ∈ B i) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧ ∀ i, IsRDis r (B i) := fun n => by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Λ hΛF hΛc
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hΛe : Λ = ∅ := card_eq_zero.1 hΛc; subst hΛe
      exact ⟨fun _ => ∅, fun _ => empty_subset _, fun _ h => (notMem_empty _ h).elim, fun _ _ _ => disjoint_empty_left _,
        fun _ T hT _ U hU V hV _ => by have hTe : T = ∅ := subset_empty.1 hT; subst hTe; rw [subset_empty.1 (coe_subset.1 hU), subset_empty.1 (coe_subset.1 hV)]⟩
    · by_contra hno
      have hwit : ∀ γ ∈ Λ, ∃ P : Fin K → Finset ℕ, (∀ j, P j ⊆ Λ) ∧ (∀ j, (P j).card ≤ l) ∧
          Pairwise (fun i j => Disjoint (P i) (P j)) ∧ ∀ j, InSpan l (P j) γ := fun γ hγ => by
        obtain ⟨A, hAsub, hAcov, hAdis, hArdis⟩ := ih (Λ.erase γ).card (by rw [card_erase_of_mem hγ, hΛc]; omega) (Λ.erase γ) ((erase_subset _ _).trans hΛF) rfl
        have hfail (j : Fin K) : ¬ IsRDis r (insert γ (A j)) := fun hok => hno ⟨Function.update A j (insert γ (A j)),
          fun i => by by_cases hij : i = j; subst hij; simpa using insert_subset hγ ((hAsub i).trans (erase_subset _ _)); simp only [Function.update_of_ne hij]; exact (hAsub i).trans (erase_subset _ _),
          fun x hx => by by_cases hxγ : x = γ; subst hxγ; exact ⟨j, by simp⟩; obtain ⟨i, hi⟩ := hAcov x (mem_erase.2 ⟨hxγ, hx⟩); by_cases hij : i = j; subst hij; exact ⟨i, by simp [hi]⟩; exact ⟨i, by simp [hij, hi]⟩,
          fun i₁ i₂ hne => by
            by_cases h1 : i₁ = j
            · subst h1; simp only [Function.update_self, Function.update_of_ne hne.symm]
              exact disjoint_insert_left.2 ⟨fun h => (mem_erase.1 (hAsub i₂ h)).1 rfl, hAdis hne⟩
            · by_cases h2 : i₂ = j
              · subst h2; simp only [Function.update_self, Function.update_of_ne h1]
                exact disjoint_insert_right.2 ⟨fun h => (mem_erase.1 (hAsub i₁ h)).1 rfl, hAdis hne⟩
              · simp only [Function.update_of_ne h1, Function.update_of_ne h2]; exact hAdis hne,
          fun i => by by_cases hij : i = j; subst hij; simpa using hok; simpa [hij] using hArdis i⟩
        choose P hPsub hPl hPspan using fun j => by simpa [← hl] using exists_inSpan_of_not_isRDis (by omega : 1 ≤ r) (hArdis j) (hfail j)
        exact ⟨P, fun j => (hPsub j).trans ((hAsub j).trans (erase_subset _ _)), hPl, fun _ _ hij => (hAdis hij).mono (hPsub _) (hPsub _), hPspan⟩
      have havg := bourgain_averaging Λ D l K hD C (fun A' hA' => (Nat.cast_le.2 (card_le_card (filter_subset_filter _ hΛF))).trans (hbound A' (hA'.trans hΛF))) hwit
      linarith [le_of_mul_le_mul_right havg (by exact_mod_cast (hΛc ▸ hn) : (0 : ℝ) < Λ.card)]

end OMA.Erdos774H1

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos774_erdos_774_R1_H2_R1.H1 := by
  intro δ hδ r hr
  set l := r - 1; set C : ℝ := (2 * (8 * l + 2) : ℝ) / δ; set D := ⌈2 * C⌉₊ + 1; set K := D ^ l
  have hD : 0 < D := Nat.succ_pos _; have hK : 0 < K := Nat.pow_pos hD
  have hCD : C / (D : ℝ) < 1 / 2 := (div_lt_iff₀ (by exact_mod_cast hD : (0 : ℝ) < D)).2 (by have := Nat.le_ceil (2 * C); push_cast [D]; linarith)
  have hprob : (1 / 2 : ℝ) < 1 - (1 - (1 : ℝ) / (D : ℝ) ^ l) ^ K := by
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have hpow : (1 - (1 : ℝ) / (D : ℝ) ^ l) ^ K ≤ Real.exp (-1) := by
      rw [show (D : ℝ) ^ l = K by exact_mod_cast rfl]
      calc (1 - (1 : ℝ) / K) ^ K ≤ (Real.exp (-(1 / (K : ℝ)))) ^ K :=
              pow_le_pow_left₀ (sub_nonneg.2 ((div_le_one hK').2 (by exact_mod_cast hK))) (by linarith [Real.add_one_le_exp (-(1 / (K : ℝ)))]) K
        _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; congr 1; field_simp
    have : Real.exp (-1) < 1 / 2 := by rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; norm_num; linarith [Real.exp_one_gt_d9]
    linarith
  refine ⟨K, hK, fun F hextract => ?_⟩
  obtain ⟨B, hBsub, hBcov, _, hBrdis⟩ := OMA.Erdos774H1.exists_k_partition F r l D K hr rfl hD C
    (fun A' _ => OMA.Erdos774H1.inSpan_filter_card_le l (by omega) δ hδ F hextract A') (hCD.trans hprob) F.card F Finset.Subset.rfl rfl
  exact ⟨B, hBsub, hBcov, hBrdis⟩
