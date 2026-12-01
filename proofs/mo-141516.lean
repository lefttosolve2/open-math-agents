import OMAStatements.S_mo_141516
import Mathlib

/-!
Disproof of mo-141516. For `k = 2` take the star with centre `0` and `m = 2h` leaves (`h` odd).
A nonempty set `F` of its edges spans `|F| + 1` vertices, so the edge-induced subgraphs with
`h + 1` vertices are exactly the `h`-sets of edges; as `h` is odd, `Δ_{h+1} = C(2h, h) ≥ 2^h`.
Hence `b ≥ h + 1`, which is not `≤ m / 4 = h / 2`, for arbitrarily large `m`.
Credit: @yhay81
-/

open OMA.S_mo_141516

private def leaf (m : ℕ) (i : Fin m) : Finset (Fin (m + 1)) := {0, i.succ}

private theorem leaf_inj (m : ℕ) : Function.Injective (leaf m) := by
  intro i j h
  have : j.succ ∈ leaf m i := by rw [h]; simp [leaf]
  simp [leaf, Fin.succ_ne_zero] at this
  exact this.symm

private def starH (m : ℕ) : Finset (Finset (Fin (m + 1))) := Finset.univ.image (leaf m)

private theorem starH_card (m : ℕ) : (starH m).card = m := by
  rw [starH, Finset.card_image_of_injective _ (leaf_inj m)]
  simp

private theorem starH_edge_card (m : ℕ) : ∀ e ∈ starH m, e.card = 2 := by
  intro e he
  simp only [starH, Finset.mem_image, Finset.mem_univ, true_and] at he
  obtain ⟨i, rfl⟩ := he
  simp [leaf, Finset.card_pair, (Fin.succ_ne_zero i).symm]

private theorem starH_conn (m : ℕ) : IsConnectedHypergraph (starH m) := by
  have to0 : ∀ x : Fin (m + 1), Relation.ReflTransGen
      (fun x y => ∃ e ∈ starH m, x ∈ e ∧ y ∈ e) x 0 := by
    intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single
        ⟨leaf m i, Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp [leaf], by simp [leaf]⟩
  have from0 : ∀ x : Fin (m + 1), Relation.ReflTransGen
      (fun x y => ∃ e ∈ starH m, x ∈ e ∧ y ∈ e) 0 x := by
    intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single
        ⟨leaf m i, Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp [leaf], by simp [leaf]⟩
  intro u v
  exact (to0 u).trans (from0 v)

private theorem span_card (m : ℕ) (G : Finset (Fin m)) (hG : G.Nonempty) :
    ((G.image (leaf m)).biUnion id).card = G.card + 1 := by
  classical
  have : (G.image (leaf m)).biUnion id = insert 0 (G.map (Fin.succEmb m)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, id, Finset.mem_insert, Finset.mem_map,
      Fin.coe_succEmb]
    constructor
    · rintro ⟨e, ⟨i, hi, rfl⟩, hx⟩
      simp only [leaf, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hi, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · obtain ⟨i, hi⟩ := hG
        exact ⟨leaf m i, ⟨i, hi, rfl⟩, by simp [leaf]⟩
      · exact ⟨leaf m i, ⟨i, hi, rfl⟩, by simp [leaf]⟩
  rw [this, Finset.card_insert_of_notMem, Finset.card_map]
  simp [Fin.succ_ne_zero]

private theorem subgraphs_starH (m h : ℕ) (hh : 1 ≤ h) :
    subgraphs (starH m) (h + 1) = (starH m).powersetCard h := by
  classical
  ext F
  simp only [subgraphs, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  constructor
  · rintro ⟨hF, hc⟩
    refine ⟨hF, ?_⟩
    obtain ⟨G, -, rfl⟩ := Finset.subset_image_iff.1 hF
    rcases G.eq_empty_or_nonempty with rfl | hG
    · simp at hc
    · rw [span_card m G hG] at hc
      rw [Finset.card_image_of_injective _ (leaf_inj m)]
      omega
  · rintro ⟨hF, hc⟩
    refine ⟨hF, ?_⟩
    obtain ⟨G, -, rfl⟩ := Finset.subset_image_iff.1 hF
    rw [Finset.card_image_of_injective _ (leaf_inj m)] at hc
    rcases G.eq_empty_or_nonempty with rfl | hG
    · simp at hc
      omega
    · rw [span_card m G hG, hc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141516.main) := by
  intro hmain
  obtain ⟨M, hM⟩ := hmain 2 (1 / 4) (by norm_num)
  set h := 2 * M + 1 with hh
  have hodd : h % 2 = 1 := by omega
  have key := hM (2 * h + 1) (starH (2 * h)) (starH_edge_card _) (starH_conn _)
    (by rw [starH_card]; omega)
  rw [starH_card] at key
  have hdelta : delta (starH (2 * h)) (h + 1) = ((2 * h).choose h : ℤ) := by
    unfold delta oddCount evenCount
    rw [subgraphs_starH _ _ (by omega)]
    have h1 : ((starH (2 * h)).powersetCard h).filter (fun F => F.card % 2 = 1) =
        (starH (2 * h)).powersetCard h := by
      apply Finset.filter_true_of_mem
      intro F hF
      rw [(Finset.mem_powersetCard.1 hF).2]; exact hodd
    have h0 : ((starH (2 * h)).powersetCard h).filter (fun F => F.card % 2 = 0) = ∅ := by
      apply Finset.filter_false_of_mem
      intro F hF
      rw [(Finset.mem_powersetCard.1 hF).2]; omega
    rw [h1, h0, Finset.card_powersetCard, starH_card]
    simp
  have hbits : h + 1 ≤ bits (starH (2 * h)) := by
    have hle : Nat.size (delta (starH (2 * h)) (h + 1)).natAbs ≤ bits (starH (2 * h)) :=
      Finset.le_sup (f := fun w => Nat.size (delta (starH (2 * h)) w).natAbs)
        (Finset.mem_range.2 (by omega))
    refine le_trans ?_ hle
    rw [hdelta, Int.natAbs_natCast]
    apply Nat.succ_le_of_lt
    rw [Nat.lt_size]
    have hc : 4 ^ h ≤ 2 * h * Nat.centralBinom h :=
      Nat.four_pow_le_two_mul_self_mul_centralBinom h (by omega)
    have h2 : ∀ t : ℕ, 2 * (t + 1) ≤ 2 ^ (t + 1) := by
      intro t
      induction t with
      | zero => norm_num
      | succ t ih => rw [pow_succ]; omega
    have h2 := h2 (2 * M)
    rw [← Nat.centralBinom_eq_two_mul_choose]
    have : 2 ^ h * 2 ^ h ≤ 2 ^ h * Nat.centralBinom h := by
      calc 2 ^ h * 2 ^ h = 4 ^ h := by rw [← mul_pow]; norm_num
        _ ≤ 2 * h * Nat.centralBinom h := hc
        _ ≤ 2 ^ h * Nat.centralBinom h := Nat.mul_le_mul_right _ h2
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  have : ((h + 1 : ℕ) : ℝ) ≤ 1 / 4 * ((2 * h : ℕ) : ℝ) :=
    le_trans (by exact_mod_cast hbits) key
  push_cast at this
  have : (0 : ℝ) ≤ h := by positivity
  linarith
