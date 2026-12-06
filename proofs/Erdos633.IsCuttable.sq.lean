import FormalConjectures.ErdosProblems.«633»

open Affine Finset
open scoped Congruent EuclideanGeometry

theorem OMA.solution : type_of% @Erdos633.IsCuttable.sq := by
  intro n T hn
  have hN : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  let up (k : Fin n × Fin n) := (k.1 : ℕ) + k.2 < n
  let c (k : Fin n × Fin n) : Fin 3 → ℕ :=
    if up k then ![n - 1 - k.1 - k.2, k.1, k.2] else ![k.1 + k.2 - n, n - 1 - k.1, n - 1 - k.2]
  let s (k : Fin n × Fin n) : ℝ := if up k then 1 else -1
  let b (k : Fin n × Fin n) : ℝ := if up k then 0 else 1
  let r (k : Fin n × Fin n) : ℝ := s k / n
  let d (k : Fin n × Fin n) (i : Fin 3) : ℝ := (c k i + b k) / n
  have hsc k : (∑ i, (c k i : ℝ)) + 3 * b k = n - s k := by
    simp only [c, b, s, Fin.sum_univ_three]; split_ifs with h
    · have : ((n - 1 - k.1 - k.2 : ℕ) : ℝ) + k.1 + k.2 + 1 = n := by exact_mod_cast (by omega : n - 1 - k.1 - k.2 + k.1 + k.2 + 1 = n)
      simp; linarith
    · have : ((k.1 + k.2 - n : ℕ) : ℝ) + (n - 1 - k.1 : ℕ) + (n - 1 - k.2 : ℕ) + 2 = n := by
        exact_mod_cast (by omega : k.1 + k.2 - n + (n - 1 - k.1) + (n - 1 - k.2) + 2 = n)
      simp; linarith
  have hsd k : ∑ i, d k i = 1 - r k := by
    simp only [d, r, ← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hsc k]
    field_simp
  have hcm k i : c k i + 1 ≤ n := by dsimp [c]; split_ifs <;> fin_cases i <;> simp <;> omega
  have hr0 k : r k ≠ 0 := by dsimp [r, s]; split_ifs <;> positivity
  have habs k : |r k| = (n : ℝ)⁻¹ := by dsimp [r, s]; split_ifs <;> simp [abs_div, abs_of_pos hN]
  let f k : ℝ² →ᵃ[ℝ] ℝ² :=
    ⟨fun p => r k • p + ∑ i, d k i • T.points i, r k • LinearMap.id, fun _ _ => by simp [smul_add]; abel⟩
  have hfi k : Function.Injective (f k) := fun _ _ h => smul_right_injective _ (hr0 k) (add_right_cancel h)
  have hsw k {u : Fin 3 → ℝ} (hu : ∑ i, u i = 1) : ∑ i, (r k * u i + d k i) = 1 := by
    rw [sum_add_distrib, ← mul_sum, hu, mul_one, hsd]; ring
  have hfa k {u : Fin 3 → ℝ} (hu : ∑ i, u i = 1) :
      f k (univ.affineCombination ℝ T.points u) = univ.affineCombination ℝ T.points (fun i => r k * u i + d k i) := by
    rw [affineCombination_eq_linear_combination _ _ _ hu, affineCombination_eq_linear_combination _ _ _ (hsw k hu)]
    dsimp [f]; rw [smul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [smul_smul, ← add_smul]
  have hnw k (u : Fin 3 → ℝ) i : (n : ℝ) * (r k * u i + d k i) = c k i + (b k + s k * u i) := by dsimp [r, d]; field_simp; ring
  let Ts k : Triangle ℝ ℝ² := T.map (f k) (hfi k)
  let e : Fin (n ^ 2) ≃ Fin n × Fin n := (finCongr (sq n)).trans finProdFinEquiv.symm
  refine ⟨fun k => Ts (e k), fun k l i j => ?_, fun k l hkl => ?_, ?_⟩
  · simp [Ts, f, edist_dist, dist_smul₀, habs]
  · dsimp only; rw [Set.disjoint_left]; intro p hp hp'
    dsimp only [Ts, Simplex.interior] at hp hp'; rw [Simplex.setInterior_map] at hp hp'
    rcases hp with ⟨_, ⟨u, hu1, hu, rfl⟩, rfl⟩; rcases hp' with ⟨_, ⟨v, hv1, hv, rfl⟩, heq⟩
    rw [hfa _ hu1, hfa _ hv1] at heq
    have hw := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ T.points).1 T.independent _ _ (hsw _ hv1) (hsw _ hu1) heq
    have hfl m (x : Fin 3 → ℝ) (hx : ∀ i, x i ∈ Set.Ioo 0 1) i : ⌊(n : ℝ) * (r m * x i + d m i)⌋₊ = c m i := by
      have := (hx i).1; have := (hx i).2; rw [hnw, Nat.floor_eq_iff (by dsimp [b, s]; split_ifs <;> linarith)]
      dsimp [b, s]; split_ifs <;> constructor <;> linarith
    have hc i : c (e l) i = c (e k) i := by rw [← hfl (e l) v hv i, ← hfl (e k) u hu i, congrFun hw i]
    have hup : up (e l) ↔ up (e k) := by
      have h1 := hsc (e l); have h2 := hsc (e k); have h3 : ∑ i, (c (e l) i : ℝ) = ∑ i, (c (e k) i : ℝ) := by simp [hc]
      dsimp [b, s] at h1 h2; split_ifs at h1 h2 <;> first | tauto | linarith
    have hc1 := hc 1; have hc2 := hc 2; dsimp [c] at hc1 hc2; split_ifs at hc1 hc2 with hl hk hk
    · exact hkl (e.injective (Prod.ext (Fin.ext (by simpa using hc1.symm)) (Fin.ext (by simpa using hc2.symm))))
    · exact absurd (hup.1 hl) hk
    · exact absurd (hup.2 hk) hl
    · simp at hc1 hc2; exact hkl (e.injective (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  · rw [e.surjective.iUnion_comp (fun k => (Ts k).closedInterior)]; ext p; simp only [Set.mem_iUnion]; constructor
    · rintro ⟨k, hp⟩; dsimp only [Ts, Simplex.closedInterior] at hp; rw [Simplex.setInterior_map] at hp
      rcases hp with ⟨_, ⟨u, hu1, hu, rfl⟩, rfl⟩; rw [hfa _ hu1, Simplex.affineCombination_mem_closedInterior_iff (hsw _ hu1)]
      intro i; have := (hu i).1; have := (hu i).2; have hm : (c k i : ℝ) + 1 ≤ n := by exact_mod_cast hcm k i
      have h1 : 0 ≤ (n : ℝ) * (r k * u i + d k i) := by rw [hnw]; dsimp [b, s]; split_ifs <;> linarith
      have h2 : (n : ℝ) * (r k * u i + d k i) ≤ n := by rw [hnw]; dsimp [b, s]; split_ifs <;> linarith
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨w, hw1, hw, rfl⟩
      have mk (k : Fin n × Fin n) (h : ∀ i, (c k i : ℝ) ≤ n * w i ∧ n * w i ≤ c k i + 1) :
          ∃ k, univ.affineCombination ℝ T.points w ∈ (Ts k).closedInterior := by
        let u i := s k * (n * w i - c k i - b k)
        have hu1 : ∑ i, u i = 1 := by
          dsimp [u]; rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum, hw1, mul_one, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
          have := hsc k; dsimp [s] at this ⊢; split_ifs at this ⊢ <;> linarith
        refine ⟨k, ?_⟩; dsimp only [Ts, Simplex.closedInterior]; rw [Simplex.setInterior_map]
        refine ⟨univ.affineCombination ℝ T.points u, ⟨u, hu1, fun i => ?_, rfl⟩, ?_⟩
        · have := h i; dsimp [u, b, s]; split_ifs <;> constructor <;> linarith
        · rw [hfa k hu1]; congr 1; funext i; refine mul_left_cancel₀ hN.ne' ?_
          rw [hnw]; dsimp [u, s]; split_ifs <;> ring
      let fl i := ⌊(n : ℝ) * w i⌋₊
      have hfl1 i : (fl i : ℝ) ≤ n * w i := Nat.floor_le (by have := (hw i).1; positivity)
      have hfl2 i : (n : ℝ) * w i < fl i + 1 := Nat.lt_floor_add_one _
      have hS1 : ∑ i, fl i ≤ n := by
        exact_mod_cast (show ((∑ i, fl i : ℕ) : ℝ) ≤ n by
          push_cast; calc ∑ i, (fl i : ℝ) ≤ ∑ i, (n : ℝ) * w i := sum_le_sum fun i _ => hfl1 i
            _ = n := by rw [← mul_sum, hw1, mul_one])
      have hS2 : n < ∑ i, fl i + 3 := by
        exact_mod_cast (show (n : ℝ) < ((∑ i, fl i + 3 : ℕ) : ℝ) by
          push_cast; calc (n : ℝ) = ∑ i, (n : ℝ) * w i := by rw [← mul_sum, hw1, mul_one]
            _ < ∑ i, ((fl i : ℝ) + 1) := sum_lt_sum_of_nonempty univ_nonempty fun i _ => hfl2 i
            _ = ∑ i, (fl i : ℝ) + 3 := by simp [sum_add_distrib])
      have mkUp (g : Fin 3 → ℕ) (hg : g 0 + g 1 + g 2 + 1 = n) (h : ∀ i, (g i : ℝ) ≤ n * w i ∧ n * w i ≤ g i + 1) := by
        refine mk (⟨g 1, by omega⟩, ⟨g 2, by omega⟩) fun i => ?_
        have hci : c (⟨g 1, by omega⟩, ⟨g 2, by omega⟩) i = g i := by
          dsimp [c, up]; rw [if_pos (by omega)]; fin_cases i <;> simp <;> omega
        rw [hci]; exact h i
      rcases (by omega : ∑ i, fl i = n ∨ ∑ i, fl i + 1 = n ∨ ∑ i, fl i + 2 = n) with hSn | hSn1 | hSn2
      · have hweq i : (n : ℝ) * w i = fl i := by
          have hsum : ∑ j, (fl j : ℝ) = ∑ j, (n : ℝ) * w j := by rw [← mul_sum, hw1, mul_one]; exact_mod_cast hSn
          exact ((sum_eq_sum_iff_of_le fun j _ => hfl1 j).1 hsum i (mem_univ i)).symm
        obtain ⟨j, hj⟩ : ∃ j : Fin 3, 1 ≤ fl j := by
          by_contra! h; have : ∑ i, fl i = 0 := sum_eq_zero fun i _ => by have := h i; omega
          omega
        let g := Function.update fl j (fl j - 1)
        refine mkUp g (by rw [Fin.sum_univ_three] at hSn; dsimp [g]; fin_cases j <;> simp at hj ⊢ <;> omega) fun i => ?_
        rw [hweq i]; dsimp [g]; by_cases h : i = j
        · subst h; simp only [Function.update_self]
          exact ⟨by exact_mod_cast Nat.sub_le _ 1, by exact_mod_cast (by omega : fl i ≤ fl i - 1 + 1)⟩
        · simp [h]
      · exact mkUp fl (by rwa [Fin.sum_univ_three] at hSn1) fun i => ⟨hfl1 i, (hfl2 i).le⟩
      · rw [Fin.sum_univ_three] at hSn2
        refine mk (⟨n - 1 - fl 1, by omega⟩, ⟨n - 1 - fl 2, by omega⟩) fun i => ?_
        have hci : c (⟨n - 1 - fl 1, by omega⟩, ⟨n - 1 - fl 2, by omega⟩) i = fl i := by
          dsimp [c, up]; rw [if_neg (by omega)]; fin_cases i <;> simp <;> omega
        rw [hci]; exact ⟨hfl1 i, (hfl2 i).le⟩
