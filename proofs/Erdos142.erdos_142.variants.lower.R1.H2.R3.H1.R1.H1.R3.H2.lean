import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3
import Mathlib

-- Pre-verified proof of PR #37679 H2 (exact endpoint Caro-Wei k-AP-free subset extraction)
-- Credit: @DPS0340

open Finset

private lemma caro_wei_general {V : Type*} [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hirr : ∀ x, ¬ adj x x) (hsymm : ∀ x y, adj x y → adj y x)
    (n : ℕ) (X : Finset V) (hXn : X.card = n) :
    ∃ B ⊆ X, (∀ x ∈ B, ∀ y ∈ B, ¬ adj x y) ∧
      ∑ v ∈ X, (1 : ℝ) / (1 + (X.filter fun w => adj v w).card : ℝ) ≤ (B.card : ℝ) := by
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    rcases X.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, subset_refl _, fun _ h => by simp at h, by simp⟩
    · obtain ⟨v, hvX, hmin⟩ := exists_min_image X (fun x => (X.filter fun w => adj x w).card) hne
      let nv := X.filter fun w => adj v w
      let S := insert v nv
      let X' := X \ S
      have hv_not_nbr : v ∉ nv := fun h => hirr v (mem_filter.mp h).2
      have hSX : S ⊆ X := insert_subset hvX (filter_subset _ _)
      have hScard : S.card = 1 + nv.card := by
        rw [card_insert_of_notMem hv_not_nbr]; omega
      have hdisj : Disjoint S X' := disjoint_sdiff
      have hunion : S ∪ X' = X := union_sdiff_of_subset hSX
      have hX'lt : X'.card < n := by
        have h1 : S.card + X'.card = X.card := by
          rw [← card_union_of_disjoint hdisj, hunion]
        omega
      obtain ⟨B', hB'X', hB'ind, hB'sum⟩ := ih X'.card hX'lt X' rfl
      have hv_not_B' : v ∉ B' := fun h => (mem_sdiff.mp (hB'X' h)).2 (mem_insert_self v _)
      refine ⟨insert v B', insert_subset hvX (hB'X'.trans sdiff_subset), ?_, ?_⟩
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hxB' <;> rcases mem_insert.mp hy with rfl | hyB'
        · exact hirr _ hxy
        · have hyX' := hB'X' hyB'
          exact (mem_sdiff.mp hyX').2 (mem_insert_of_mem (mem_filter.mpr
            ⟨(mem_sdiff.mp hyX').1, hxy⟩))
        · have hxX' := hB'X' hxB'
          exact (mem_sdiff.mp hxX').2 (mem_insert_of_mem (mem_filter.mpr
            ⟨(mem_sdiff.mp hxX').1, hsymm _ _ hxy⟩))
        · exact hB'ind x hxB' y hyB' hxy
      · have hSsum : ∑ u ∈ S, (1 : ℝ) / (1 + (X.filter fun w => adj u w).card : ℝ) ≤ 1 := by
          have hle : ∑ u ∈ S, (1 : ℝ) / (1 + (X.filter fun w => adj u w).card : ℝ) ≤
              ∑ _u ∈ S, (1 : ℝ) / (1 + nv.card : ℝ) := by
            apply sum_le_sum; intro u hu
            have hpos : (0 : ℝ) < 1 + (nv.card : ℝ) := by positivity
            exact one_div_le_one_div_of_le hpos
              (by exact_mod_cast Nat.add_le_add_left (hmin u (hSX hu)) 1)
          have hconst : ∑ _u ∈ S, (1 : ℝ) / (1 + nv.card : ℝ) =
              (S.card : ℝ) * ((1 : ℝ) / (1 + nv.card : ℝ)) := by
            simp [sum_const, nsmul_eq_mul]
          have hne0 : (1 + (nv.card : ℝ)) ≠ 0 := by positivity
          have hone : (S.card : ℝ) * ((1 : ℝ) / (1 + nv.card : ℝ)) = 1 := by
            rw [hScard]; push_cast; rw [mul_one_div_cancel hne0]
          linarith
        have hX'sum : ∑ u ∈ X', (1 : ℝ) / (1 + (X.filter fun w => adj u w).card : ℝ) ≤
            ∑ u ∈ X', (1 : ℝ) / (1 + (X'.filter fun w => adj u w).card : ℝ) := by
          apply sum_le_sum; intro u _
          have hcard_le : (X'.filter fun w => adj u w).card ≤ (X.filter fun w => adj u w).card :=
            card_le_card (filter_subset_filter _ sdiff_subset)
          have hpos : (0 : ℝ) < 1 + ((X'.filter fun w => adj u w).card : ℝ) := by positivity
          exact one_div_le_one_div_of_le hpos
            (by exact_mod_cast Nat.add_le_add_left hcard_le 1)
        have hsplit : ∑ u ∈ X, (1 : ℝ) / (1 + (X.filter fun w => adj u w).card : ℝ) =
            ∑ u ∈ S, (1 : ℝ) / (1 + (X.filter fun w => adj u w).card : ℝ) +
            ∑ u ∈ X', (1 : ℝ) / (1 + (X.filter fun w => adj u w).card : ℝ) := by
          rw [← hunion, sum_union hdisj]
        rw [hsplit, card_insert_of_notMem hv_not_B']
        push_cast
        linarith

private lemma cs_inv_nat {V : Type*} (A : Finset V) (f : V → ℕ) :
    ((A.card : ℝ)) ^ 2 ≤
      (∑ v ∈ A, (1 + f v : ℝ)) * (∑ v ∈ A, (1 : ℝ) / (1 + f v : ℝ)) := by
  have h1 : (A.card : ℝ) = ∑ v ∈ A,
      Real.sqrt (1 + f v : ℝ) * (1 / Real.sqrt (1 + f v : ℝ)) := by
    have : ∀ v ∈ A, Real.sqrt (1 + f v : ℝ) * (1 / Real.sqrt (1 + f v : ℝ)) = 1 := by
      intro v _
      have hp : Real.sqrt (1 + f v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [mul_one_div_cancel hp]
    rw [sum_congr rfl this]; simp
  have h2 := sum_mul_sq_le_sq_mul_sq A
    (fun v => Real.sqrt (1 + f v : ℝ)) (fun v => 1 / Real.sqrt (1 + f v : ℝ))
  rw [← h1] at h2
  have hsq1 : ∑ v ∈ A, Real.sqrt (1 + f v : ℝ) ^ 2 = ∑ v ∈ A, (1 + f v : ℝ) :=
    sum_congr rfl fun v _ => Real.sq_sqrt (by positivity)
  have hsq2 : ∑ v ∈ A, (1 / Real.sqrt (1 + f v : ℝ)) ^ 2 = ∑ v ∈ A, (1 : ℝ) / (1 + f v : ℝ) := by
    apply sum_congr rfl; intro v _
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  rwa [hsq1, hsq2] at h2

theorem test_37679_H2 :
    ∀ (p : ℕ) (hp : p.Prime), letI : NeZero p := ⟨hp.ne_zero⟩
      ∀ k : ℕ, 2 ≤ k → ∀ A : Finset (ZMod p), ∃ B ⊆ A,
        (∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ B) → d = 0) ∧
        A.card ^ 2 ≤ B.card * (univ.filter fun u : ZMod p × ZMod p =>
          ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A).card := by
  classical
  intro p hp
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  intro k hk A
  let K := univ.filter fun u : ZMod p × ZMod p =>
    ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A
  have htriv : A.card ≤ K.card := by
    have hsub : A.image (fun a => (a, (0 : ZMod p))) ⊆ K := by
      intro u hu
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
      exact mem_filter.mpr ⟨mem_univ _, fun _ => by simpa using ha⟩
    calc A.card
        = (A.image (fun a => (a, (0 : ZMod p)))).card :=
          (card_image_of_injective _ fun _ _ h => congrArg Prod.fst h).symm
      _ ≤ K.card := card_le_card hsub
  by_cases hpk : p < k
  · by_cases hnt : ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : Fin k, a + (i.val : ZMod p) * d ∈ A
    · obtain ⟨a, d, hd, hAP⟩ := hnt
      have hAuniv : A = univ := by
        ext x
        simp only [mem_univ, iff_true]
        let t : ZMod p := (x - a) * d⁻¹
        have hlt : t.val < k := lt_trans (ZMod.val_lt t) hpk
        have hm := hAP ⟨t.val, hlt⟩
        have hcast : ((⟨t.val, hlt⟩ : Fin k).val : ZMod p) = t := ZMod.natCast_zmod_val t
        rw [hcast] at hm
        have hcalc : a + t * d = x := by
          dsimp [t]; rw [mul_assoc, inv_mul_cancel₀ hd, mul_one, add_sub_cancel]
        rwa [hcalc] at hm
      have hKuniv : K = univ := by
        ext u; simp [K, hAuniv]
      refine ⟨{0}, by simp [hAuniv], ?_, ?_⟩
      · intro a d h
        have h0 := mem_singleton.mp (h ⟨0, by omega⟩)
        have h1 := mem_singleton.mp (h ⟨1, by omega⟩)
        simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at h0 h1
        rw [h0, zero_add] at h1
        exact h1
      · simp [hAuniv, sq]
    · push Not at hnt
      refine ⟨A, subset_refl _, fun a d h => by_contra fun hd => ?_, ?_⟩
      · obtain ⟨i, hi⟩ := hnt a d hd; exact hi (h i)
      · rw [sq]; exact Nat.mul_le_mul_left A.card htriv
  · -- Case p ≥ k: ((k - 1 : ℕ) : ZMod p) ≠ 0
    have hkm1_ne : ((k - 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ (k - 1) := (ZMod.natCast_eq_zero_iff (k - 1) p).mp h0
      have hle : p ≤ k - 1 := Nat.le_of_dvd (by omega) hdvd
      omega
    -- Symmetric endpoint adjacency on ZMod p
    let adj : ZMod p → ZMod p → Prop := fun x y =>
      x ≠ y ∧ ∃ d : ZMod p, ((k - 1 : ℕ) : ZMod p) * d = y - x ∧
        ∀ i : Fin k, x + (i.val : ZMod p) * d ∈ A
    have hadj_symm : ∀ x y, adj x y → adj y x := by
      rintro x y ⟨hxy, d, hd, hAP⟩
      refine ⟨hxy.symm, -d, by linear_combination -hd, fun i => ?_⟩
      let j : Fin k := ⟨k - 1 - i.val, by omega⟩
      have hj : (j.val : ZMod p) = ((k - 1 : ℕ) : ZMod p) - (i.val : ZMod p) := by
        have : j.val + i.val = k - 1 := by dsimp [j]; omega
        have hcast : ((j.val + i.val : ℕ) : ZMod p) = ((k - 1 : ℕ) : ZMod p) :=
          congrArg Nat.cast this
        push_cast at hcast
        linear_combination hcast
      have hterm : y + (i.val : ZMod p) * (-d) = x + (j.val : ZMod p) * d := by
        rw [hj]; linear_combination -hd
      rw [hterm]
      exact hAP j
    obtain ⟨B, hBA, hBind, hBsum⟩ := caro_wei_general adj (fun _ h => h.1 rfl) hadj_symm A.card A rfl
    refine ⟨B, hBA, ?_, ?_⟩
    · intro a d hAP
      by_contra hd
      have haB : a ∈ B := by simpa using hAP ⟨0, by omega⟩
      have hbB : a + ((k - 1 : ℕ) : ZMod p) * d ∈ B := hAP ⟨k - 1, by omega⟩
      have hne : a ≠ a + ((k - 1 : ℕ) : ZMod p) * d := by
        intro heq
        have h0 : ((k - 1 : ℕ) : ZMod p) * d = 0 := by linear_combination -heq
        exact (mul_eq_zero.mp h0).elim hkm1_ne hd
      exact hBind a haB _ hbB ⟨hne, d, by ring, fun i => hBA (hAP i)⟩
    · -- Cauchy-Schwarz + ∑_{x ∈ A} (1 + deg(x)) ≤ K.card
      let nbr : ZMod p → Finset (ZMod p) := fun v => A.filter fun w => adj v w
      have hdeg_le : ∑ x ∈ A, (1 + (nbr x).card) ≤ K.card := by
        have hpt : ∀ x ∈ A, 1 + (nbr x).card ≤
            (univ.filter fun d : ZMod p => ∀ i : Fin k, x + (i.val : ZMod p) * d ∈ A).card := by
          intro x hx
          let Dx := univ.filter fun d : ZMod p => ∀ i : Fin k, x + (i.val : ZMod p) * d ∈ A
          have h0in : (0 : ZMod p) ∈ Dx := mem_filter.mpr ⟨mem_univ _, fun _ => by simpa using hx⟩
          have hsub : (nbr x).card ≤ (Dx.erase 0).card := by
            refine card_le_card_of_injOn (fun y => (y - x) * ((k - 1 : ℕ) : ZMod p)⁻¹) ?_ ?_
            · intro y hy
              obtain ⟨_, hxy, d, hd, hAP⟩ := mem_filter.mp hy
              have hd_eq : (y - x) * ((k - 1 : ℕ) : ZMod p)⁻¹ = d := by
                rw [← hd, mul_comm ((k - 1 : ℕ) : ZMod p) d, mul_assoc,
                  mul_inv_cancel₀ hkm1_ne, mul_one]
              dsimp only
              rw [hd_eq]
              have hd_ne : d ≠ 0 := by
                intro h0; rw [h0, mul_zero] at hd; exact hxy (sub_eq_zero.mp hd.symm).symm
              exact mem_erase.mpr ⟨hd_ne, mem_filter.mpr ⟨mem_univ _, hAP⟩⟩
            · intro y₁ _ y₂ _ heq
              have hmul := congrArg (· * ((k - 1 : ℕ) : ZMod p)) heq
              dsimp at hmul
              rw [mul_assoc, inv_mul_cancel₀ hkm1_ne, mul_one,
                mul_assoc, inv_mul_cancel₀ hkm1_ne, mul_one] at hmul
              linear_combination hmul
          have herase := card_erase_add_one h0in
          change 1 + (nbr x).card ≤ Dx.card
          omega
        have hsum_K : ∑ x ∈ A,
            (univ.filter fun d : ZMod p => ∀ i : Fin k, x + (i.val : ZMod p) * d ∈ A).card ≤
            K.card := by
          have hbij : (A.sigma fun x => univ.filter fun d : ZMod p =>
              ∀ i : Fin k, x + (i.val : ZMod p) * d ∈ A).card ≤ K.card := by
            refine card_le_card_of_injOn (fun u => (u.1, u.2)) ?_ ?_
            · intro u hu
              have h2 := (mem_sigma.mp hu).2
              exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h2).2⟩
            · intro u₁ _ u₂ _ heq
              exact Sigma.ext (congrArg Prod.fst heq) (heq_of_eq (congrArg Prod.snd heq))
          simpa [card_sigma] using hbij
        exact (sum_le_sum hpt).trans hsum_K
      have hcs := cs_inv_nat A (fun v => (nbr v).card)
      have hdeg_R : ∑ v ∈ A, (1 + (nbr v).card : ℝ) ≤ (K.card : ℝ) := by
        have h : (∑ v ∈ A, (1 + (nbr v).card) : ℕ) ≤ K.card := hdeg_le
        exact_mod_cast h
      have hreal : ((A.card : ℝ)) ^ 2 ≤ (B.card : ℝ) * (K.card : ℝ) := by
        have hnn2 : (0 : ℝ) ≤ ∑ v ∈ A, (1 : ℝ) / (1 + (nbr v).card : ℝ) :=
          sum_nonneg fun _ _ => by positivity
        have hmul := mul_le_mul hdeg_R hBsum hnn2 (Nat.cast_nonneg _)
        linarith
      exact_mod_cast hreal

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3.H2 := test_37679_H2
