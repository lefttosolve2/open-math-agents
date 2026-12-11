import OMAStatements.S_mo_242454

namespace OMA.P_mo_242454

open scoped BigOperators
open OMA.S_mo_242454

private lemma sameColor_subset_occupied {m g : ℕ} (b : Bins m g) (c : Fin g) :
    sameColor b c ⊆ occupied b := by
  intro i hi
  simp only [sameColor, occupied, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  simp [hi]

private lemma occupied_update_none {m g : ℕ} (b : Bins m g) (i₀ : Fin m) (c : Fin g)
    (hi₀ : b i₀ = none) :
    (occupied (Function.update b i₀ (some c))).card = (occupied b).card + 1 := by
  have heq : occupied (Function.update b i₀ (some c)) = insert i₀ (occupied b) := by
    ext i
    simp only [occupied, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  have hnot : i₀ ∉ occupied b := by
    simp [occupied, hi₀]
  rw [heq, Finset.card_insert_of_notMem hnot]

private lemma sameColor_update_none {m g : ℕ} (b : Bins m g) (i₀ : Fin m) (c : Fin g)
    (hi₀ : b i₀ = none) :
    (fun c' => (sameColor (Function.update b i₀ (some c)) c').card) =
      Function.update (fun c' => (sameColor b c').card) c ((sameColor b c).card + 1) := by
  funext c'
  by_cases hc : c' = c
  · subst hc
    rw [Function.update_self]
    have heq : sameColor (Function.update b i₀ (some c')) c' = insert i₀ (sameColor b c') := by
      ext i
      simp only [sameColor, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases h : i = i₀
      · subst h; simp
      · simp [h]
    have hnot : i₀ ∉ sameColor b c' := by
      simp [sameColor, hi₀]
    rw [heq, Finset.card_insert_of_notMem hnot]
  · rw [Function.update_of_ne hc]
    congr 1
    ext i
    simp only [sameColor, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : i = i₀
    · subst h
      simp [hi₀, Ne.symm hc]
    · simp [Function.update_of_ne h]

private lemma badHistories_eq_recurrence (m k g : ℕ) :
    ∀ (cs : List (Fin g)) (b : Bins m g),
      badHistories k b cs =
        recurrence m k (occupied b).card (fun c => (sameColor b c).card) cs := by
  intro cs
  induction cs with
  | nil =>
    intro b; rfl
  | cons c cs ih =>
    intro b
    unfold badHistories recurrence
    dsimp only
    let S : Finset (Fin m) := Finset.univ \ sameColor b c
    let O : Finset (Fin m) := occupied b \ sameColor b c
    let F : Finset (Fin m) → ℕ := fun d =>
      match advance b c d with
      | none => m.choose k ^ cs.length
      | some b' => badHistories k b' cs
    have hOS : O ⊆ S := Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl
    have hScard : S.card = m - (sameColor b c).card := by
      dsimp [S]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hOcard : O.card = (occupied b).card - (sameColor b c).card := by
      dsimp [O]
      rw [Finset.card_sdiff_of_subset (sameColor_subset_occupied b c)]
    have hS_sub_draws : S.powersetCard k ⊆ draws m k :=
      Finset.powersetCard_mono (Finset.subset_univ S)
    have hO_sub_S : O.powersetCard k ⊆ S.powersetCard k :=
      Finset.powersetCard_mono hOS
    have hsplit1 :
        ∑ d ∈ draws m k, F d =
          ∑ d ∈ S.powersetCard k, F d + ∑ d ∈ draws m k \ S.powersetCard k, F d := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS_sub_draws]
    have hsplit2 :
        ∑ d ∈ S.powersetCard k, F d =
          ∑ d ∈ O.powersetCard k, F d + ∑ d ∈ S.powersetCard k \ O.powersetCard k, F d := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hO_sub_S]
    change ∑ d ∈ draws m k, F d = _
    rw [hsplit1, hsplit2]
    have hsumA :
        ∑ d ∈ draws m k \ S.powersetCard k, F d =
        (m.choose k - (m - (sameColor b c).card).choose k) *
          recurrence m k (occupied b).card (fun c => (sameColor b c).card) cs := by
      have hcongr : ∀ d ∈ draws m k \ S.powersetCard k,
          F d = recurrence m k (occupied b).card (fun c => (sameColor b c).card) cs := by
        intro d hd
        rw [Finset.mem_sdiff] at hd
        have hd_notS : ¬ d ⊆ S := by
          intro hsub
          apply hd.2
          rw [Finset.mem_powersetCard]
          exact ⟨hsub, (Finset.mem_powersetCard.mp hd.1).2⟩
        dsimp [F]
        unfold advance
        rw [if_neg hd_notS]
        exact ih b
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul,
        Finset.card_sdiff_of_subset hS_sub_draws, draws, Finset.card_powersetCard,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hScard]
    have hsumB :
        ∑ d ∈ O.powersetCard k, F d =
        ((occupied b).card - (sameColor b c).card).choose k * m.choose k ^ cs.length := by
      have hcongr : ∀ d ∈ O.powersetCard k, F d = m.choose k ^ cs.length := by
        intro d hd
        have hdO : d ⊆ O := (Finset.mem_powersetCard.mp hd).1
        have hdS : d ⊆ S := hdO.trans hOS
        have hnot : ¬ (newBins b d).Nonempty := by
          rintro ⟨i, hi⟩
          rw [newBins, Finset.mem_filter] at hi
          have hiO : i ∈ O := hdO hi.1
          rw [Finset.mem_sdiff] at hiO
          have hiOcc : b i ≠ none := (Finset.mem_filter.mp hiO.1).2
          exact hiOcc hi.2
        dsimp [F]
        unfold advance
        rw [if_pos hdS, dif_neg hnot]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul,
        Finset.card_powersetCard, hOcard]
    have hsumC :
        ∑ d ∈ S.powersetCard k \ O.powersetCard k, F d =
        ((m - (sameColor b c).card).choose k - ((occupied b).card - (sameColor b c).card).choose k) *
          recurrence m k ((occupied b).card + 1)
            (Function.update (fun c => (sameColor b c).card) c ((sameColor b c).card + 1)) cs := by
      have hcongr : ∀ d ∈ S.powersetCard k \ O.powersetCard k,
          F d = recurrence m k ((occupied b).card + 1)
            (Function.update (fun c => (sameColor b c).card) c ((sameColor b c).card + 1)) cs := by
        intro d hd
        rw [Finset.mem_sdiff] at hd
        have hdS : d ⊆ S := (Finset.mem_powersetCard.mp hd.1).1
        have hne : (newBins b d).Nonempty := by
          by_contra hnot
          apply hd.2
          rw [Finset.mem_powersetCard]
          refine ⟨?_, (Finset.mem_powersetCard.mp hd.1).2⟩
          intro i hi
          have hiS : i ∈ S := hdS hi
          rw [Finset.mem_sdiff] at hiS ⊢
          refine ⟨?_, hiS.2⟩
          simp only [occupied, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hnone
          exact hnot ⟨i, Finset.mem_filter.mpr ⟨hi, hnone⟩⟩
        dsimp [F]
        unfold advance
        rw [if_pos hdS, dif_pos hne]
        dsimp only
        have hmin_mem : (newBins b d).min' hne ∈ newBins b d := Finset.min'_mem _ hne
        have hmin_none : b ((newBins b d).min' hne) = none := (Finset.mem_filter.mp hmin_mem).2
        rw [ih, occupied_update_none b _ c hmin_none, sameColor_update_none b _ c hmin_none]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul,
        Finset.card_sdiff_of_subset hO_sub_S, Finset.card_powersetCard, Finset.card_powersetCard,
        hScard, hOcard]
    rw [hsumA, hsumB, hsumC]
    ring

private lemma sum_range_choose (n k : ℕ) :
    ∑ j ∈ Finset.range n, j.choose k = n.choose (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    ring

private lemma recurrence_le (m k g : ℕ) :
    ∀ (cs : List (Fin g)) (u : ℕ) (count : Fin g → ℕ), u ≤ m →
      recurrence m k u count cs * m.choose k ≤
        (∑ j ∈ Finset.range cs.length, (u + j).choose k) * m.choose k ^ cs.length := by
  intro cs
  induction cs with
  | nil =>
    intro u count _
    simp [recurrence]
  | cons c cs ih =>
    intro u count hum
    unfold recurrence
    dsimp only [List.length_cons]
    set total := m.choose k
    set misses := (m - count c).choose k
    set fails := (u - count c).choose k
    have hfm : fails ≤ misses := Nat.choose_le_choose k (Nat.sub_le_sub_right hum (count c))
    have hmt : misses ≤ total := Nat.choose_le_choose k (Nat.sub_le m (count c))
    have hfu : fails ≤ u.choose k := Nat.choose_le_choose k (Nat.sub_le u (count c))
    have hsum_mono :
        ∑ j ∈ Finset.range cs.length, (u + j).choose k ≤
          ∑ j ∈ Finset.range cs.length, (u + 1 + j).choose k := by
      refine Finset.sum_le_sum fun j _ => Nat.choose_le_choose k (by omega)
    have hterm1 : fails * total ^ cs.length * total ≤ u.choose k * total ^ (cs.length + 1) := by
      rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_right _ hfu
    have hterm2 :
        (total - misses) * recurrence m k u count cs * total ≤
          (total - misses) * (∑ j ∈ Finset.range cs.length, (u + 1 + j).choose k) *
            total ^ cs.length := by
      calc (total - misses) * recurrence m k u count cs * total
          = (total - misses) * (recurrence m k u count cs * total) := by ring
        _ ≤ (total - misses) * ((∑ j ∈ Finset.range cs.length, (u + j).choose k) * total ^ cs.length) :=
            Nat.mul_le_mul_left _ (ih u count hum)
        _ ≤ (total - misses) * ((∑ j ∈ Finset.range cs.length, (u + 1 + j).choose k) * total ^ cs.length) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsum_mono)
        _ = (total - misses) * (∑ j ∈ Finset.range cs.length, (u + 1 + j).choose k) *
              total ^ cs.length := by ring
    have hterm3 :
        (misses - fails) *
          recurrence m k (u + 1) (Function.update count c (count c + 1)) cs * total ≤
        (misses - fails) * (∑ j ∈ Finset.range cs.length, (u + 1 + j).choose k) *
          total ^ cs.length := by
      by_cases hlt : u < m
      · calc (misses - fails) *
              recurrence m k (u + 1) (Function.update count c (count c + 1)) cs * total
            = (misses - fails) *
                (recurrence m k (u + 1) (Function.update count c (count c + 1)) cs * total) := by ring
          _ ≤ (misses - fails) *
                ((∑ j ∈ Finset.range cs.length, (u + 1 + j).choose k) * total ^ cs.length) :=
              Nat.mul_le_mul_left _ (ih (u + 1) _ (by omega))
          _ = (misses - fails) * (∑ j ∈ Finset.range cs.length, (u + 1 + j).choose k) *
                total ^ cs.length := by ring
      · have heq : u = m := by omega
        have hmf : misses - fails = 0 := by
          dsimp [misses, fails]
          rw [heq, Nat.sub_self]
        rw [hmf]
        simp
    have hsum_coeff : (total - misses) + (misses - fails) ≤ total := by omega
    have h23 :
        (total - misses) * (∑ j ∈ Finset.range cs.length, (u + 1 + j).choose k) * total ^ cs.length +
        (misses - fails) * (∑ j ∈ Finset.range cs.length, (u + 1 + j).choose k) * total ^ cs.length ≤
        (∑ j ∈ Finset.range cs.length, (u + 1 + j).choose k) * total ^ (cs.length + 1) := by
      calc (total - misses) * (∑ j ∈ Finset.range cs.length, (u + 1 + j).choose k) * total ^ cs.length +
            (misses - fails) * (∑ j ∈ Finset.range cs.length, (u + 1 + j).choose k) * total ^ cs.length
          = ((total - misses) + (misses - fails)) *
              ((∑ j ∈ Finset.range cs.length, (u + 1 + j).choose k) * total ^ cs.length) := by ring
        _ ≤ total * ((∑ j ∈ Finset.range cs.length, (u + 1 + j).choose k) * total ^ cs.length) :=
            Nat.mul_le_mul_right _ hsum_coeff
        _ = (∑ j ∈ Finset.range cs.length, (u + 1 + j).choose k) * total ^ (cs.length + 1) := by
            rw [pow_succ]; ring
    have hshift :
        ∑ j ∈ Finset.range (cs.length + 1), (u + j).choose k =
          u.choose k + ∑ j ∈ Finset.range cs.length, (u + 1 + j).choose k := by
      rw [Finset.sum_range_succ']
      simp only [add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by congr 1; omega
    calc (fails * total ^ cs.length +
            (total - misses) * recurrence m k u count cs +
            (misses - fails) *
              recurrence m k (u + 1) (Function.update count c (count c + 1)) cs) * total
        = fails * total ^ cs.length * total +
          ((total - misses) * recurrence m k u count cs * total +
            (misses - fails) *
              recurrence m k (u + 1) (Function.update count c (count c + 1)) cs * total) := by ring
      _ ≤ u.choose k * total ^ (cs.length + 1) +
          ((∑ j ∈ Finset.range cs.length, (u + 1 + j).choose k) * total ^ (cs.length + 1)) :=
          Nat.add_le_add hterm1 ((Nat.add_le_add hterm2 hterm3).trans h23)
      _ = (u.choose k + ∑ j ∈ Finset.range cs.length, (u + 1 + j).choose k) *
            total ^ (cs.length + 1) := by ring
      _ = (∑ j ∈ Finset.range (cs.length + 1), (u + j).choose k) *
            total ^ (cs.length + 1) := by rw [hshift]

end OMA.P_mo_242454

theorem OMA.solution : type_of% @OMA.S_mo_242454.main := by
  refine ⟨fun m k g b cs => OMA.P_mo_242454.badHistories_eq_recurrence m k g cs b, ?_⟩
  intro m k g cs hkm
  unfold OMA.S_mo_242454.failureProbability
  have hpos : (0 : ℝ) < (m.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkm
  have hpow_pos : (0 : ℝ) < (m.choose k : ℝ) ^ cs.length := pow_pos hpos cs.length
  rw [div_le_div_iff₀ hpow_pos hpos]
  have hrec := OMA.P_mo_242454.badHistories_eq_recurrence m k g cs (fun _ => none)
  have hocc : (OMA.S_mo_242454.occupied (m := m) (g := g) (fun _ => none)).card = 0 := by
    simp [OMA.S_mo_242454.occupied]
  have hsc : (fun c : Fin g => (OMA.S_mo_242454.sameColor (m := m) (g := g) (fun _ => none) c).card) =
      fun _ => 0 := by
    funext c; simp [OMA.S_mo_242454.sameColor]
  rw [hocc, hsc] at hrec
  have hle_nat := OMA.P_mo_242454.recurrence_le m k g cs 0 (fun _ => 0) (Nat.zero_le m)
  rw [← hrec] at hle_nat
  simp only [zero_add, OMA.P_mo_242454.sum_range_choose] at hle_nat
  exact_mod_cast hle_nat
