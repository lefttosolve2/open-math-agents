import FormalConjectures.ErdosProblems.«732»

namespace P732
open Finset Fintype
open scoped BigOperators LinearAlgebra.Projectivization Classical

noncomputable section

private def enc (q : ℕ) (c : Fin (q - 2) → Fin q) : Multiset ℕ :=
  Multiset.replicate (q ^ 2 + q + 1 - ∑ j, (c j).val) 3 + ∑ j, Multiset.replicate (c j).val (j.val + 4)

private lemma enc_inj (q : ℕ) : Function.Injective (enc q) := fun c d hcd => by
  have hcnt (f : Fin (q - 2) → Fin q) (j : Fin (q - 2)) : (enc q f).count (j.val + 4) = (f j).val := by
    simp only [enc, Multiset.count_add, Multiset.count_replicate, Multiset.count_sum',
      if_neg (show 3 ≠ j.val + 4 by omega), zero_add]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; exact if_neg fun h => hkj (Fin.ext (by omega))
    · simp
  funext j; exact Fin.ext (by rw [← hcnt c j, ← hcnt d j, hcd])

private abbrev PG (q : ℕ) [Fact q.Prime] := ℙ (ZMod q) (Fin 3 → ZMod q)
private local instance pgFintype (q : ℕ) [Fact q.Prime] : Fintype (PG q) := Fintype.ofFinite (PG q)

private lemma card_PG (q : ℕ) [Fact q.Prime] : Fintype.card (PG q) = q ^ 2 + q + 1 := by
  rw [← Nat.card_eq_fintype_card, Projectivization.card_of_finrank (n := 3) (ZMod q) (Fin 3 → ZMod q) (by simp)]
  simp only [Nat.card_eq_fintype_card, ZMod.card]; norm_num [sum_range_succ, pow_two]; ring

theorem main : type_of% @Erdos732.erdos_732.parts.ii := by
  refine ⟨1 / 128, by norm_num, Filter.eventually_atTop.mpr ⟨65536 ^ 2, fun n hn => ?_⟩⟩
  let s := Nat.sqrt n; let k := s / 4; let r := s / 8
  have hs : 65536 ≤ s := Nat.le_sqrt'.mpr hn
  obtain ⟨q, hqP, hkq, hqk⟩ := Nat.exists_prime_lt_and_le_two_mul k (by dsimp [k]; omega)
  have hq5 : 5 ≤ q := by dsimp [k] at hkq; omega
  have hqn : q ^ 2 + q + 1 ≤ n := by
    have : 2 * q ≤ s := by dsimp [k] at hqk; omega
    exact (show q ^ 2 + q + 1 ≤ s ^ 2 by nlinarith).trans (Nat.sqrt_le' n)
  let _ : Fact q.Prime := ⟨hqP⟩
  have hord : Configuration.ProjectivePlane.order (PG q) (PG q) = q := by
    have hc := Configuration.ProjectivePlane.card_points (PG q) (PG q); rw [card_PG q] at hc
    by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
  let lPts (l : PG q) : Finset (PG q) := univ.filter (· ∈ l)
  have hlPts (l : PG q) : (lPts l).card = q + 1 := by
    calc (lPts l).card = Fintype.card {p : PG q // p ∈ l} := (Fintype.card_subtype _).symm
      _ = Configuration.pointCount (PG q) l := by rw [Configuration.pointCount, Nat.card_eq_fintype_card]
      _ = q + 1 := by rw [Configuration.ProjectivePlane.pointCount_eq, hord]
  let ι : PG q ↪ Fin n := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [card_PG q] using hqn))
  have hex (c : Fin (q - 2) → Fin q) : ∃ l ∈ Hypergraph.blockSizeProfiles n, (l : Multiset ℕ).filter (3 ≤ ·) = enc q c := by
    let m := enc q c
    have hcsum : (∑ j, (c j).val) ≤ q ^ 2 + q + 1 := by
      have h1 : (∑ j, (c j).val) ≤ (q - 2) * (q - 1) :=
        (sum_le_sum (g := fun _ => q - 1) fun j _ => by omega).trans_eq (by simp)
      have hq1 : q - 1 + 1 = q := by omega
      have hq2 : q - 2 + 2 = q := by omega
      nlinarith
    have hmc : m.card = q ^ 2 + q + 1 := by
      simp only [m, enc, Multiset.card_add, Multiset.card_replicate, Multiset.card_sum]; exact Nat.sub_add_cancel hcsum
    let e : PG q ≃ m := Fintype.equivOfCardEq (by rw [card_PG q, Multiset.card_coe, hmc])
    let des (l : PG q) : ℕ := (e l : ℕ)
    have hdb (l : PG q) : 3 ≤ des l ∧ des l ≤ q + 1 := by
      rcases Multiset.mem_add.mp (Multiset.coe_mem : des l ∈ m) with h3 | hs'
      · have h3' : des l = 3 := Multiset.eq_of_mem_replicate h3; omega
      · obtain ⟨j, -, hr'⟩ := Multiset.mem_sum.mp hs'; have hr'' : des l = j.val + 4 := Multiset.eq_of_mem_replicate hr'; have := j.isLt; omega
    have hch (l : PG q) : ∃ s ⊆ lPts l, s.card = des l := exists_subset_card_eq (by rw [hlPts]; exact (hdb l).2)
    let X (l : PG q) := Classical.choose (hch l)
    have hXs l : X l ⊆ lPts l := (Classical.choose_spec (hch l)).1
    have hXc l : (X l).card = des l := (Classical.choose_spec (hch l)).2
    let A (l : PG q) : Finset (Fin n) := (X l).map ι
    have hAc l : (A l).card = des l := by simp [A, hXc]
    have hpart : ∀ ⦃x y : Fin n⦄, x ≠ y → ∀ ⦃i j : PG q⦄, x ∈ A i → y ∈ A i → x ∈ A j → y ∈ A j → i = j := by
      intro x y hxy i j hxi hyi hxj hyj
      obtain ⟨px, hpxi, hpx⟩ := mem_map.mp hxi; obtain ⟨py, hpyi, hpy⟩ := mem_map.mp hyi
      obtain ⟨px', hpxj, hpx'⟩ := mem_map.mp hxj; obtain ⟨py', hpyj, hpy'⟩ := mem_map.mp hyj
      obtain rfl := ι.injective (hpx.trans hpx'.symm); obtain rfl := ι.injective (hpy.trans hpy'.symm)
      exact (Configuration.Nondegenerate.eq_or_eq (mem_filter.mp (hXs i hpxi)).2 (mem_filter.mp (hXs i hpyi)).2
        (mem_filter.mp (hXs j hpxj)).2 (mem_filter.mp (hXs j hpyj)).2).resolve_left fun h => hxy (by rw [← hpx, ← hpy, h])
    have hAinj : Function.Injective A := fun i j hij => by
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by rw [hAc]; have := (hdb i).1; omega : 1 < (A i).card)
      exact hpart hxy hx hy (hij ▸ hx) (hij ▸ hy)
    let U : Finset (Finset (Fin n)) := (univ.powersetCard 2).filter fun S => ∀ l, ¬ S ⊆ A l
    let H : Finset (Finset (Fin n)) := univ.map ⟨A, hAinj⟩ ∪ U
    have hdis : Disjoint (univ.map ⟨A, hAinj⟩) U := disjoint_left.mpr fun S hS1 hS2 => by
      obtain ⟨l, -, rfl⟩ := mem_map.mp hS1
      have h1 : (A l).card = 2 := (mem_powersetCard.mp (mem_filter.mp hS2).1).2
      rw [hAc] at h1; have := (hdb l).1; omega
    refine ⟨H.blockSizeProfile, mem_image.mpr ⟨H, mem_filter.mpr ⟨mem_powerset.mpr fun _ _ => mem_powerset.mpr (subset_univ _), ?_, ?_⟩, rfl⟩, ?_⟩
    · intro S hS; rcases mem_union.mp hS with h1 | h2
      · obtain ⟨l, -, rfl⟩ := mem_map.mp h1; change 2 ≤ (A l).card; rw [hAc]; have := (hdb l).1; omega
      · rw [(mem_powersetCard.mp (mem_filter.mp h2).1).2]
    · intro S hS
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hS
      by_cases hcov : ∃ l, {x, y} ⊆ A l
      · obtain ⟨l, hl⟩ := hcov
        refine ⟨A l, ⟨mem_union_left _ (mem_map.mpr ⟨l, mem_univ _, rfl⟩), hl⟩, ?_⟩
        rintro B ⟨hBH, hSB⟩; rcases mem_union.mp hBH with h1 | h2
        · obtain ⟨l', -, rfl⟩ := mem_map.mp h1
          change A l' = A l; rw [hpart hxy (hl (by simp)) (hl (by simp)) (hSB (by simp)) (hSB (by simp))]
        · exact ((mem_filter.mp h2).2 l (by rw [← eq_of_subset_of_card_le hSB (by rw [(mem_powersetCard.mp (mem_filter.mp h2).1).2, card_pair hxy])]; exact hl)).elim
      · push Not at hcov
        refine ⟨{x, y}, ⟨mem_union_right _ (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair hxy⟩, hcov⟩), Subset.rfl⟩, ?_⟩
        rintro B ⟨hBH, hSB⟩; rcases mem_union.mp hBH with h1 | h2
        · obtain ⟨l, -, rfl⟩ := mem_map.mp h1; exact (hcov l hSB).elim
        · exact (eq_of_subset_of_card_le hSB (by rw [(mem_powersetCard.mp (mem_filter.mp h2).1).2, card_pair hxy])).symm
    · simp only [Finset.blockSizeProfile, Multiset.sort_eq]
      have hHv : H.val = (univ.map ⟨A, hAinj⟩).val + U.val := by
        rw [show H = (univ.map ⟨A, hAinj⟩).disjUnion U hdis from (Finset.disjUnion_eq_union _ _ _).symm, Finset.disjUnion_val]
      rw [hHv, Multiset.map_add, Multiset.filter_add]
      have hU0 : (U.val.map Finset.card).filter (3 ≤ ·) = 0 := Multiset.filter_eq_nil.2 fun a ha => by
        obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.mp ha; rw [(mem_powersetCard.mp (mem_filter.mp (Finset.mem_def.mpr hS)).1).2]; omega
      have hAm : (univ.map ⟨A, hAinj⟩).val.map Finset.card = m := by
        rw [Finset.map_val, Multiset.map_map]
        have h1 : (univ.val.map fun l => (A l).card) = univ.val.map des := Multiset.map_congr rfl fun l _ => hAc l
        have h2 := congrArg (Multiset.map fun z : m => (z : ℕ)) (Multiset.map_univ_val_equiv e)
        rw [Multiset.map_map, Multiset.map_univ_coe] at h2; exact h1.trans h2
      rw [hU0, add_zero, hAm]
      exact Multiset.filter_eq_self.2 fun a ha => by
        rcases Multiset.mem_add.mp ha with h3 | hs'
        · have := Multiset.eq_of_mem_replicate h3; omega
        · obtain ⟨j, -, hr'⟩ := Multiset.mem_sum.mp hs'; have := Multiset.eq_of_mem_replicate hr'; omega
  let f (c : Fin (q - 2) → Fin q) : List ℕ := Classical.choose (hex c)
  have hf_mem c : f c ∈ Hypergraph.blockSizeProfiles n := (Classical.choose_spec (hex c)).1
  have hf_fil c : (f c : Multiset ℕ).filter (3 ≤ ·) = enc q c := (Classical.choose_spec (hex c)).2
  have hf_inj : Function.Injective f := fun c d hcd => enc_inj q (by rw [← hf_fil c, ← hf_fil d, hcd])
  have hcard : q ^ (q - 2) ≤ (Hypergraph.blockSizeProfiles n).card := by
    have := card_le_card (show (univ.image f) ⊆ Hypergraph.blockSizeProfiles n from fun _ h => by obtain ⟨c, -, rfl⟩ := mem_image.mp h; exact hf_mem c)
    rwa [card_image_of_injective _ hf_inj, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
  have hrq : r ≤ q - 2 := by dsimp [r, k] at hkq ⊢; omega
  have hrr : r ^ r ≤ (Hypergraph.blockSizeProfiles n).card :=
    (Nat.pow_le_pow_left (hrq.trans (Nat.sub_le q 2)) r).trans ((Nat.pow_le_pow_right (by omega) hrq).trans hcard)
  have hr8 : 8192 ≤ r := by dsimp [r]; omega
  have hsr : s + 1 ≤ r ^ 2 := by
    have : s + 1 ≤ 8 * r + 8 := by dsimp [r]; omega
    nlinarith
  have hn_r4 : n ≤ r ^ 4 := calc n ≤ (s + 1) ^ 2 := (Nat.lt_succ_sqrt' n).le
    _ ≤ (r ^ 2) ^ 2 := Nat.pow_le_pow_left hsr 2
    _ = r ^ 4 := by ring
  have hsqrt : Real.sqrt n ≤ 32 * (r : ℝ) := (Real.real_sqrt_lt_nat_sqrt_succ (a := n)).le.trans (by exact_mod_cast (show s + 1 ≤ 32 * r by dsimp [r]; omega))
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by nlinarith)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hnr4 : (n : ℝ) ≤ (r : ℝ) ^ 4 := by exact_mod_cast hn_r4
  have hlog : Real.log n ≤ 4 * Real.log r := (Real.log_le_log hnpos hnr4).trans_eq (by rw [Real.log_pow]; norm_num)
  have harg : (1 / 128 : ℝ) * Real.sqrt n * Real.log n ≤ (r : ℝ) * Real.log r := by
    have := mul_le_mul hsqrt hlog (Real.log_natCast_nonneg n) (by positivity); linarith
  calc Real.exp ((1 / 128 : ℝ) * Real.sqrt n * Real.log n) ≤ Real.exp ((r : ℝ) * Real.log r) := Real.exp_le_exp.mpr harg
    _ = ((r ^ r : ℕ) : ℝ) := by rw [Real.exp_nat_mul, Real.exp_log hrpos]; norm_num
    _ ≤ _ := by exact_mod_cast hrr

end
end P732

theorem OMA.solution : type_of% @Erdos732.erdos_732.parts.ii := P732.main
