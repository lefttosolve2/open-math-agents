import OMAStatements.S_arxiv_2101_01100

namespace OMA.P_arxiv_2101_01100

open OMA.S_arxiv_2101_01100 Finset

theorem sum_coord {k n : ℕ} (f : Fin k → Fin k → Fin n → Fin n → ℝ) :
    ∑ c : Coord k n, f c.1.1.1 c.1.1.2 c.2.1 c.2.2 =
      ∑ l : Fin k, ∑ l' : Fin k,
        if l < l' then ∑ u : Fin n, ∑ u' : Fin n, f l l' u u' else 0 := by
  rw [Fintype.sum_prod_type]
  have h := Finset.sum_subtype (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2)
    (p := fun p : Fin k × Fin k => p.1 < p.2) (F := inferInstance) (by simp)
    (fun p => ∑ x : Fin n × Fin n, f p.1 p.2 x.1 x.2)
  rw [← h, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]

theorem inner_lt {k n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i i' : Fin k)
    (h : i < i') (v v' : Fin n) :
    ∑ c : Coord k n, phi G i v c * phi G i' v' c = if G.Adj v v' then 1 else 0 := by
  have hp : ∀ c : Coord k n, phi G i v c * phi G i' v' c =
      if c = (⟨(i, i'), h⟩, v, v') then (if G.Adj v v' then 1 else 0) else 0 := by
    rintro ⟨⟨⟨l, l'⟩, hl⟩, u, u'⟩
    simp only [phi, Prod.mk.injEq, Subtype.mk.injEq, mul_ite, mul_one, mul_zero]
    simp only at hl
    split_ifs <;> first | rfl | (exfalso; grind)
  rw [Finset.sum_congr rfl (fun c _ => hp c)]
  simp

theorem inner_ne {k n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i i' : Fin k)
    (h : i ≠ i') (v v' : Fin n) :
    ∑ c : Coord k n, phi G i v c * phi G i' v' c = if G.Adj v v' then 1 else 0 := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · exact inner_lt G i i' h1 v v'
  · rw [Finset.sum_congr rfl (fun c _ => mul_comm _ _), inner_lt G i' i h1 v' v]
    simp only [G.adj_comm v' v]

theorem card_side {k : ℕ} (i : Fin k) :
    ((univ.filter fun l' : Fin k => i < l').card : ℝ) + (univ.filter fun l : Fin k => l < i).card
      = (k : ℝ) - 1 := by
  have h : (univ.filter fun l' : Fin k => i < l').card + (univ.filter fun l : Fin k => l < i).card
      = k - 1 := by
    rw [Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio, Fin.card_Ioi, Fin.card_Iio]
    have := i.2
    omega
  have hk : 1 ≤ k := by have := i.2; omega
  rw [← Nat.cast_add, h, Nat.cast_sub hk, Nat.cast_one]

theorem norm_phi {k n D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree D) (i : Fin k) (v : Fin n) :
    ∑ c : Coord k n, phi G i v c ^ 2 = (D : ℝ) * ((k : ℝ) - 1) := by
  have hdeg : ∀ w : Fin n, ∑ u : Fin n, (if G.Adj w u then (1 : ℝ) else 0) = D := by
    intro w
    rw [Finset.sum_boole, ← hG w, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  have hp : ∀ c : Coord k n, phi G i v c ^ 2 =
      (fun (l l' : Fin k) (u u' : Fin n) =>
        if G.Adj u u' ∧ ((l = i ∧ u = v) ∨ (l' = i ∧ u' = v)) then (1 : ℝ) else 0)
        c.1.1.1 c.1.1.2 c.2.1 c.2.2 := by
    intro c
    simp only [phi]
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl (fun c _ => hp c)]
  refine (sum_coord (fun (l l' : Fin k) (u u' : Fin n) =>
    if G.Adj u u' ∧ ((l = i ∧ u = v) ∨ (l' = i ∧ u' = v)) then (1 : ℝ) else 0)).trans ?_
  have hin : ∀ l l' : Fin k, l < l' →
      (∑ u : Fin n, ∑ u' : Fin n,
        if G.Adj u u' ∧ ((l = i ∧ u = v) ∨ (l' = i ∧ u' = v)) then (1 : ℝ) else 0) =
      (if l = i then (D : ℝ) else 0) + (if l' = i then (D : ℝ) else 0) := by
    intro l l' hl
    by_cases h1 : l = i
    · have h2 : l' ≠ i := fun h2 => by rw [h1, h2] at hl; exact lt_irrefl _ hl
      simp only [h1, h2, true_and, false_and, or_false, if_true, if_false, add_zero]
      rw [Finset.sum_eq_single v]
      · simpa using hdeg v
      · intro u _ hu
        simp [hu]
      · simp
    · by_cases h2 : l' = i
      · simp only [h1, h2, true_and, false_and, false_or, if_true, if_false, zero_add]
        rw [Finset.sum_comm, Finset.sum_eq_single v]
        · simpa [G.adj_comm] using hdeg v
        · intro u _ hu
          simp [hu]
        · simp
      · simp [h1, h2]
  have hin' : ∀ l l' : Fin k,
      (if l < l' then (∑ u : Fin n, ∑ u' : Fin n,
        if G.Adj u u' ∧ ((l = i ∧ u = v) ∨ (l' = i ∧ u' = v)) then (1 : ℝ) else 0) else 0) =
      (if l = i ∧ i < l' then (D : ℝ) else 0) + (if l' = i ∧ l < i then (D : ℝ) else 0) := by
    intro l l'
    by_cases hl : l < l'
    · rw [if_pos hl, hin l l' hl]
      congr 1
      · by_cases h1 : l = i
        · subst h1
          simp [hl]
        · simp [h1]
      · by_cases h2 : l' = i
        · subst h2
          simp [hl]
        · simp [h2]
    · rw [if_neg hl]
      have a1 : ¬ (l = i ∧ i < l') := fun h => hl (h.1 ▸ h.2)
      have a2 : ¬ (l' = i ∧ l < i) := fun h => hl (h.1 ▸ h.2)
      simp [a1, a2]
  simp only [hin', Finset.sum_add_distrib]
  have e1 : ∑ l : Fin k, ∑ l' : Fin k, (if l = i ∧ i < l' then (D : ℝ) else 0) =
      D * (univ.filter fun l' : Fin k => i < l').card := by
    rw [Finset.sum_eq_single i]
    · simp [Finset.sum_ite, mul_comm]
    · intro l _ hl
      simp [hl]
    · simp
  have e2 : ∑ l : Fin k, ∑ l' : Fin k, (if l' = i ∧ l < i then (D : ℝ) else 0) =
      D * (univ.filter fun l : Fin k => l < i).card := by
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · simp [Finset.sum_ite, mul_comm]
    · intro l _ hl
      simp [hl]
    · simp
  rw [e1, e2, ← mul_add, card_side]

theorem mean_min {k : ℕ} (hk : 0 < k) {C : Type} [Fintype C] (z : Fin k → C → ℝ) :
    ⨅ y : C → ℝ, ∑ i : Fin k, ∑ c : C, (z i c - y c) ^ 2 =
      ∑ i : Fin k, ∑ c : C, z i c ^ 2 - 1 / (k : ℝ) * ∑ c : C, (∑ i : Fin k, z i c) ^ 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have key : ∀ y : C → ℝ, ∑ i : Fin k, ∑ c : C, (z i c - y c) ^ 2 =
      (∑ i : Fin k, ∑ c : C, z i c ^ 2 - 1 / (k : ℝ) * ∑ c : C, (∑ i : Fin k, z i c) ^ 2) +
        (k : ℝ) * ∑ c : C, (y c - (∑ i : Fin k, z i c) / k) ^ 2 := by
    intro y
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i c => z i c ^ 2), Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h : ∑ i : Fin k, (z i c - y c) ^ 2 =
        ∑ i : Fin k, z i c ^ 2 - 2 * y c * ∑ i : Fin k, z i c + k * y c ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h]
    field_simp
    ring
  refine le_antisymm ?_ ?_
  · refine (ciInf_le ⟨0, ?_⟩ (fun c => (∑ i : Fin k, z i c) / k)).trans ?_
    · rintro _ ⟨y, rfl⟩
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun c _ => sq_nonneg _
    · rw [key]
      simp
  · refine le_ciInf fun y => ?_
    rw [key]
    have : 0 ≤ (k : ℝ) * ∑ c : C, (y c - (∑ i : Fin k, z i c) / k) ^ 2 :=
      mul_nonneg hk'.le (Finset.sum_nonneg fun c _ => sq_nonneg _)
    linarith

theorem sym_count {k : ℕ} (R : Fin k → Fin k → Prop) [DecidableRel R]
    (hR : ∀ a b, R a b → R b a) :
    ∑ a : Fin k, ∑ b : Fin k, (if a ≠ b ∧ R a b then (1 : ℝ) else 0) =
      2 * ((univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ R p.1 p.2).card : ℝ) := by
  have h1 : ((univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ R p.1 p.2).card : ℝ) =
      ∑ a : Fin k, ∑ b : Fin k, (if a < b ∧ R a b then (1 : ℝ) else 0) := by
    rw [← Finset.sum_boole, Fintype.sum_prod_type]
  have h2 : ∀ a b : Fin k, (if a ≠ b ∧ R a b then (1 : ℝ) else 0) =
      (if a < b ∧ R a b then (1 : ℝ) else 0) + (if b < a ∧ R b a then (1 : ℝ) else 0) := by
    intro a b
    have hs : R b a ↔ R a b := ⟨hR b a, hR a b⟩
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt, hs]
  simp only [h2, Finset.sum_add_distrib]
  rw [h1, two_mul]
  congr 1
  rw [Finset.sum_comm]

theorem total_pairs (k : ℕ) :
    2 * ((univ.filter fun p : Fin k × Fin k => p.1 < p.2).card : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  have h := sym_count (k := k) (fun _ _ => True) (fun _ _ h => h)
  simp only [and_true] at h
  rw [← h]
  have h3 : ∀ a : Fin k, ∑ b : Fin k, (if a ≠ b then (1 : ℝ) else 0) = (k : ℝ) - 1 := by
    intro a
    have : ∀ b : Fin k, (if a ≠ b then (1 : ℝ) else 0) = 1 - (if a = b then 1 else 0) := by
      intro b
      by_cases hab : a = b <;> simp [hab]
    simp [this]
  rw [Finset.sum_congr rfl (fun a _ => h3 a)]
  simp
  ring

theorem formula {k n D : ℕ} (hk : 0 < k) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree D) (j : Fin k → Fin n) :
    ⨅ y : Coord k n → ℝ, cost G j y =
      (D : ℝ) * ((k : ℝ) - 1) ^ 2 - 2 / (k : ℝ) * (edgeCount G j : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h0 := mean_min hk (fun i : Fin k => phi G i (j i))
  have hc : (fun y : Coord k n → ℝ => cost G j y) =
      fun y => ∑ i : Fin k, ∑ c : Coord k n, (phi G i (j i) c - y c) ^ 2 := rfl
  rw [hc, h0]
  have hsq : ∑ c : Coord k n, (∑ i : Fin k, phi G i (j i) c) ^ 2 =
      ∑ i : Fin k, ∑ i' : Fin k, ∑ c : Coord k n, phi G i (j i) c * phi G i' (j i') c := by
    simp only [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have hterm : ∀ i i' : Fin k, ∑ c : Coord k n, phi G i (j i) c * phi G i' (j i') c =
      (if i = i' then (D : ℝ) * ((k : ℝ) - 1) else 0) +
        (if i ≠ i' ∧ G.Adj (j i) (j i') then (1 : ℝ) else 0) := by
    intro i i'
    by_cases h : i = i'
    · subst h
      have := norm_phi G hG i (j i)
      simp only [sq] at this
      simp [this]
    · rw [inner_ne G i i' h]
      simp [h]
  have hs := sym_count (fun a b : Fin k => G.Adj (j a) (j b)) (fun a b h => h.symm)
  rw [hsq]
  simp only [hterm, Finset.sum_add_distrib, norm_phi G hG]
  rw [hs]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, edgeCount]
  field_simp
  ring

theorem edge_le {k n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (j : Fin k → Fin n) :
    edgeCount G j ≤ (univ.filter fun p : Fin k × Fin k => p.1 < p.2).card := by
  refine Finset.card_le_card fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact hp.1

end OMA.P_arxiv_2101_01100

open OMA.S_arxiv_2101_01100 OMA.P_arxiv_2101_01100 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01100.main := by
  intro n k D hk hn G _ hG
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hT := total_pairs k
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hF : Fstar G k = ⨅ j : Fin k → Fin n,
      ((D : ℝ) * ((k : ℝ) - 1) ^ 2 - 2 / (k : ℝ) * (edgeCount G j : ℝ)) := by
    unfold Fstar
    exact iInf_congr fun j => formula hk G hG j
  have hbd : ∀ j : Fin k → Fin n,
      (D : ℝ) * ((k : ℝ) - 1) ^ 2 - (k : ℝ) + 1 ≤
        (D : ℝ) * ((k : ℝ) - 1) ^ 2 - 2 / (k : ℝ) * (edgeCount G j : ℝ) := by
    intro j
    have h1 : (edgeCount G j : ℝ) ≤ (univ.filter fun p : Fin k × Fin k => p.1 < p.2).card := by
      exact_mod_cast edge_le G j
    have h2 : 2 / (k : ℝ) * (edgeCount G j : ℝ) ≤
        2 / (k : ℝ) * (univ.filter fun p : Fin k × Fin k => p.1 < p.2).card :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 / (k : ℝ) * ((univ.filter fun p : Fin k × Fin k => p.1 < p.2).card : ℝ) =
        (k : ℝ) - 1 := by
      rw [div_mul_eq_mul_div, hT]
      field_simp
    linarith
  refine ⟨fun i i' h v v' => inner_ne G i i' h v v', fun i v => norm_phi G hG i v,
    fun j => formula hk G hG j, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    rw [hF]
    refine le_antisymm ?_ (le_ciInf hbd)
    let e := s.equivFinOfCardEq hs.card_eq
    refine (ciInf_le (Set.finite_range _).bddBelow (fun a => (e.symm a : Fin n))).trans ?_
    have hE : edgeCount G (fun a => (e.symm a : Fin n)) =
        (univ.filter fun p : Fin k × Fin k => p.1 < p.2).card := by
      unfold edgeCount
      congr 1
      refine Finset.filter_congr fun p _ => ?_
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      refine hs.isClique (e.symm p.1).2 (e.symm p.2).2 fun hval => ?_
      exact h.ne (e.symm.injective (Subtype.ext hval))
    rw [hE]
    have h3 : 2 / (k : ℝ) * ((univ.filter fun p : Fin k × Fin k => p.1 < p.2).card : ℝ) =
        (k : ℝ) - 1 := by
      rw [div_mul_eq_mul_div, hT]
      field_simp
    linarith
  · intro hfree
    rw [hF, ge_iff_le]
    refine le_ciInf fun j => ?_
    have hex : ∃ a b : Fin k, a < b ∧ ¬ G.Adj (j a) (j b) := by
      by_contra hcon
      push Not at hcon
      have hadj : ∀ a b : Fin k, a ≠ b → G.Adj (j a) (j b) := by
        intro a b hab
        rcases lt_or_gt_of_ne hab with h | h
        · exact hcon a b h
        · exact (hcon b a h).symm
      have hinj : Function.Injective j := by
        intro a b hab
        by_contra hne
        have := hadj a b hne
        rw [hab] at this
        exact G.irrefl this
      refine hfree (univ.image j) ?_
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact hadj a b fun hab => hxy (by rw [hab])
      · rw [Finset.card_image_of_injective _ hinj]
        simp
    obtain ⟨a, b, hab, hnadj⟩ := hex
    have hlt : edgeCount G j < (univ.filter fun p : Fin k × Fin k => p.1 < p.2).card := by
      refine Finset.card_lt_card ⟨fun p hp => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.1
      · have hm : (a, b) ∈ univ.filter fun p : Fin k × Fin k => p.1 < p.2 := by
          simp [hab]
        have := hsub hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact hnadj this.2
    have h1 : (edgeCount G j : ℝ) + 1 ≤ (univ.filter fun p : Fin k × Fin k => p.1 < p.2).card := by
      exact_mod_cast hlt
    have h2 : 2 / (k : ℝ) * ((edgeCount G j : ℝ) + 1) ≤
        2 / (k : ℝ) * (univ.filter fun p : Fin k × Fin k => p.1 < p.2).card :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 / (k : ℝ) * ((univ.filter fun p : Fin k × Fin k => p.1 < p.2).card : ℝ) =
        (k : ℝ) - 1 := by
      rw [div_mul_eq_mul_div, hT]
      field_simp
    have h4 : 2 / (k : ℝ) * ((edgeCount G j : ℝ) + 1) =
        2 / (k : ℝ) * (edgeCount G j : ℝ) + 2 / (k : ℝ) := by ring
    linarith
