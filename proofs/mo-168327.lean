import OMAStatements.S_mo_168327
import Mathlib

namespace MO168327

open OMA.S_mo_168327

noncomputable def Q (c : ℝ) : Point := !₂[c, (1 + c ^ 2) / 2]

lemma Q_zero (c : ℝ) : Q c 0 = c := by simp [Q]

lemma Q_one (c : ℝ) : Q c 1 = (1 + c ^ 2) / 2 := by simp [Q]

lemma pt_ext {z w : Point} (h0 : z 0 = w 0) (h1 : z 1 = w 1) : z = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma mem_spoke {z : Point} {c : ℝ} (h : z ∈ segment ℝ (0 : Point) (Q c)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z 0 = t * c ∧ z 1 = t * ((1 + c ^ 2) / 2) := by
  rw [segment_eq_image] at h
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := h
  refine ⟨t, ht0, ht1, ?_, ?_⟩
  · simp [Q]
  · simp [Q]

lemma mem_chord {z : Point} {d e : ℝ} (h : z ∈ segment ℝ (Q d) (Q e)) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z 0 = (1 - s) * d + s * e ∧
      z 1 = (1 - s) * ((1 + d ^ 2) / 2) + s * ((1 + e ^ 2) / 2) := by
  rw [segment_eq_image] at h
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := h
  refine ⟨t, ht0, ht1, ?_, ?_⟩
  · simp [Q]
  · simp [Q]

lemma Q_ne_zero (c : ℝ) : Q c ≠ 0 := by
  intro h
  have h1 : Q c 1 = (0 : Point) 1 := by rw [h]
  rw [Q_one] at h1
  have h2 : (0 : Point) 1 = 0 := rfl
  rw [h2] at h1
  nlinarith [sq_nonneg c]

lemma spoke_spoke {z : Point} {c d : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (hd0 : 0 < d)
    (hd1 : d ≤ 1 / 2) (hcd : c ≠ d)
    (h1 : z ∈ segment ℝ (0 : Point) (Q c)) (h2 : z ∈ segment ℝ (0 : Point) (Q d)) : z = 0 := by
  obtain ⟨t, ht0, ht1, hz0, hz1⟩ := mem_spoke h1
  obtain ⟨s, hs0, hs1, hw0, hw1⟩ := mem_spoke h2
  have e0 : t * c = s * d := by rw [← hz0, hw0]
  have e1 : t * (1 + c ^ 2) = s * (1 + d ^ 2) := by linarith
  have key : t * ((c - d) * (1 - c * d)) = 0 := by
    linear_combination (1 + d ^ 2) * e0 - d * e1
  have hcd' : c - d ≠ 0 := sub_ne_zero.2 hcd
  have hcd2 : 1 - c * d ≠ 0 := by nlinarith
  have ht : t = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · exact h
    · exact absurd h (mul_ne_zero hcd' hcd2)
  subst ht
  have h2 : (0 : Point) 0 = 0 := rfl
  have h3 : (0 : Point) 1 = 0 := rfl
  exact pt_ext (by rw [hz0, h2]; ring) (by rw [hz1, h3]; ring)

lemma spoke_chord {z : Point} {c d e : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (hde : d ≠ e)
    (h1 : z ∈ segment ℝ (0 : Point) (Q c)) (h2 : z ∈ segment ℝ (Q d) (Q e)) :
    z = Q c ∧ (z = Q d ∨ z = Q e) := by
  obtain ⟨t, ht0, ht1, hz0, hz1⟩ := mem_spoke h1
  obtain ⟨s, hs0, hs1, hw0, hw1⟩ := mem_chord h2
  have key : s * (1 - s) * (d - e) ^ 2 + (1 - t) * (1 - t * c ^ 2) = 0 := by
    have a1 : 2 * z 1 - 1 - (z 0) ^ 2 = -((1 - t) * (1 - t * c ^ 2)) := by
      rw [hz0, hz1]; ring
    have a2 : 2 * z 1 - 1 - (z 0) ^ 2 = s * (1 - s) * (d - e) ^ 2 := by
      rw [hw0, hw1]; ring
    linarith
  have p1 : 0 ≤ s * (1 - s) * (d - e) ^ 2 :=
    mul_nonneg (mul_nonneg hs0 (by linarith)) (sq_nonneg _)
  have hc2 : c ^ 2 ≤ 1 / 4 := by nlinarith
  have p3 : 0 < 1 - t * c ^ 2 := by nlinarith
  have p2 : 0 ≤ (1 - t) * (1 - t * c ^ 2) := mul_nonneg (by linarith) p3.le
  have q1 : (1 - t) * (1 - t * c ^ 2) = 0 := by linarith
  have q2 : s * (1 - s) * (d - e) ^ 2 = 0 := by linarith
  have t1 : t = 1 := by
    rcases mul_eq_zero.1 q1 with h | h
    · linarith
    · linarith
  have hs : s = 0 ∨ s = 1 := by
    have h3 : (d - e) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 hde)
    rcases mul_eq_zero.1 q2 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · left; exact h
      · right; linarith
    · exact absurd h h3
  subst t1
  refine ⟨pt_ext (by rw [hz0, Q_zero]; ring) (by rw [hz1, Q_one]; ring), ?_⟩
  rcases hs with rfl | rfl
  · left; exact pt_ext (by rw [hw0, Q_zero]; ring) (by rw [hw1, Q_one]; ring)
  · right; exact pt_ext (by rw [hw0, Q_zero]; ring) (by rw [hw1, Q_one]; ring)

lemma mem_avail {n : ℕ} (x : Fin n → Point) (t : Set Point) :
    t ∈ availableEdges x ↔ ∃ a b, x a ≠ x b ∧ segment ℝ (x a) (x b) = t := by
  classical
  simp [availableEdges]

lemma mem_graphs {n : ℕ} (x : Fin n → Point) (G : Finset (Set Point)) :
    G ∈ noncrossingGraphs x ↔ G ⊆ availableEdges x ∧
      ∀ s ∈ G, ∀ t ∈ G, s ≠ t → s ∩ t ⊆ endpoints x s ∩ endpoints x t := by
  classical
  simp [noncrossingGraphs]

lemma spoke_free {n : ℕ} (x : Fin n → Point)
    (hx : ∀ i, x i = 0 ∨ ∃ c, 0 < c ∧ c ≤ 1 / 2 ∧ x i = Q c)
    (i0 i1 : Fin n) (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (h0 : x i0 = 0) (h1 : x i1 = Q c)
    (t : Set Point) (ht : t ∈ availableEdges x) (hne : t ≠ segment ℝ (0 : Point) (Q c)) :
    segment ℝ (0 : Point) (Q c) ∩ t ⊆
      endpoints x (segment ℝ (0 : Point) (Q c)) ∩ endpoints x t := by
  rw [mem_avail] at ht
  obtain ⟨a, b, hab, rfl⟩ := ht
  rintro z ⟨hz1, hz2⟩
  have key : (z = 0 ∨ z = Q c) ∧ (z = x a ∨ z = x b) := by
    rcases hx a with ha | ⟨d, hd0, hd1, ha⟩ <;> rcases hx b with hb | ⟨e, he0, he1, hb⟩
    · exact absurd (ha.trans hb.symm) hab
    · rw [ha, hb] at hz2 hne
      have hce : c ≠ e := fun h => hne (by rw [h])
      have h3 := spoke_spoke hc0 hc1 he0 he1 hce hz1 hz2
      exact ⟨Or.inl h3, Or.inl (h3.trans ha.symm)⟩
    · rw [ha, hb, segment_symm] at hz2 hne
      have hcd : c ≠ d := fun h => hne (by rw [h])
      have h3 := spoke_spoke hc0 hc1 hd0 hd1 hcd hz1 hz2
      exact ⟨Or.inl h3, Or.inr (h3.trans hb.symm)⟩
    · rw [ha, hb] at hz2
      have hde : d ≠ e := fun h => hab (by rw [ha, hb, h])
      obtain ⟨h3, h4⟩ := spoke_chord hc0 hc1 hde hz1 hz2
      exact ⟨Or.inr h3, h4.imp (fun h => h.trans ha.symm) (fun h => h.trans hb.symm)⟩
  refine ⟨⟨i0, i1, ?_, ?_, ?_⟩, ⟨a, b, hab, rfl, key.2⟩⟩
  · rw [h0, h1]; exact (Q_ne_zero c).symm
  · rw [h0, h1]
  · rw [h0, h1]; exact key.1

lemma toggle_count {n : ℕ} (x : Fin n → Point) (e : Set Point) (he : e ∈ availableEdges x)
    (hfree : ∀ t ∈ availableEdges x, t ≠ e → e ∩ t ⊆ endpoints x e ∩ endpoints x t) :
    2 * ((noncrossingGraphs x).filter (fun G => e ∈ G)).card = (noncrossingGraphs x).card := by
  classical
  have hbij : ((noncrossingGraphs x).filter (fun G => e ∈ G)).card =
      ((noncrossingGraphs x).filter (fun G => e ∉ G)).card := by
    apply Finset.card_bij (fun G _ => G.erase e)
    · intro G hG
      rw [Finset.mem_filter] at hG ⊢
      obtain ⟨hG, heG⟩ := hG
      rw [mem_graphs] at hG ⊢
      refine ⟨⟨(Finset.erase_subset _ _).trans hG.1, ?_⟩, Finset.notMem_erase _ _⟩
      intro s hs t ht hst
      exact hG.2 s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht) hst
    · intro G hG G' hG' h
      rw [Finset.mem_filter] at hG hG'
      rw [← Finset.insert_erase hG.2, ← Finset.insert_erase hG'.2, h]
    · intro H hH
      rw [Finset.mem_filter] at hH
      obtain ⟨hH, heH⟩ := hH
      rw [mem_graphs] at hH
      refine ⟨insert e H, ?_, Finset.erase_insert heH⟩
      rw [Finset.mem_filter, mem_graphs]
      refine ⟨⟨Finset.insert_subset he hH.1, ?_⟩, Finset.mem_insert_self _ _⟩
      intro s hs t ht hst
      rw [Finset.mem_insert] at hs ht
      rcases hs with hs | hs <;> rcases ht with ht | ht
      · exact absurd (hs.trans ht.symm) hst
      · rw [hs]; exact hfree t (hH.1 ht) (fun h => hst (hs.trans h.symm))
      · rw [ht, Set.inter_comm, Set.inter_comm (endpoints x s)]
        exact hfree s (hH.1 hs) (fun h => hst (h.trans ht.symm))
      · exact hH.2 s hs t ht hst
  have h2 := Finset.card_filter_add_card_filter_not (s := noncrossingGraphs x) (fun G => e ∈ G)
  omega

lemma diam_spoke (c : ℝ) : (1 / 2 : ℝ) ≤ Metric.diam (segment ℝ (0 : Point) (Q c)) := by
  rw [← convexHull_pair, convexHull_diam, Metric.diam_pair, dist_zero_left,
    EuclideanSpace.norm_eq]
  apply Real.le_sqrt_of_sq_le
  rw [Fin.sum_univ_two, Q_zero, Q_one]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg c, sq_nonneg (c ^ 2)]

noncomputable def cc (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

lemma cc_pos (j : ℕ) : 0 < cc j := by
  unfold cc; positivity

lemma cc_le (j : ℕ) (hj : 1 ≤ j) : cc j ≤ 1 / 2 := by
  unfold cc
  have h : (1 : ℝ) ≤ j := by exact_mod_cast hj
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma cc_inj {j k : ℕ} (h : cc j = cc k) : j = k := by
  unfold cc at h
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [div_eq_div_iff hj.ne' hk.ne'] at h
  have : (j : ℝ) = k := by linarith
  exact_mod_cast this

noncomputable def cfg (m : ℕ) : Fin (m + 1) → Point :=
  fun i => if (i : ℕ) = 0 then 0 else Q (cc i)

lemma cfg_cases (m : ℕ) (i : Fin (m + 1)) :
    cfg m i = 0 ∨ ∃ c, 0 < c ∧ c ≤ 1 / 2 ∧ cfg m i = Q c := by
  unfold cfg
  by_cases h : (i : ℕ) = 0
  · left; simp [h]
  · right
    exact ⟨cc i, cc_pos _, cc_le _ (by omega), by simp [h]⟩

lemma cfg_square (m : ℕ) (i : Fin (m + 1)) (j : Fin 2) : cfg m i j ∈ Set.Icc (0 : ℝ) 1 := by
  rcases cfg_cases m i with h | ⟨c, hc0, hc1, h⟩
  · rw [h]
    have : (0 : Point) j = 0 := rfl
    rw [this]; simp
  · rw [h]
    fin_cases j
    · show Q c 0 ∈ _
      rw [Q_zero]; constructor <;> linarith
    · show Q c 1 ∈ _
      rw [Q_one]; constructor <;> nlinarith

noncomputable def spoke (k : ℕ) : Set Point := segment ℝ (0 : Point) (Q (cc (k + 1)))

lemma spoke_inj {j k : ℕ} (h : spoke j = spoke k) : j = k := by
  by_contra hne
  have h1 : Q (cc (j + 1)) ∈ spoke j := right_mem_segment _ _ _
  have h2 : Q (cc (j + 1)) ∈ spoke k := h ▸ h1
  have hcc : cc (j + 1) ≠ cc (k + 1) := fun h => hne (by have := cc_inj h; omega)
  exact Q_ne_zero _ (spoke_spoke (cc_pos _) (cc_le _ (by omega)) (cc_pos _) (cc_le _ (by omega))
    hcc h1 h2)

lemma spoke_avail (m k : ℕ) (hk : k < m) : spoke k ∈ availableEdges (cfg m) := by
  rw [mem_avail]
  refine ⟨⟨0, by omega⟩, ⟨k + 1, by omega⟩, ?_, ?_⟩
  · simp only [cfg]
    simp
    exact (Q_ne_zero _).symm
  · simp only [cfg]
    simp [spoke]

lemma spoke_free' (m k : ℕ) (hk : k < m) (t : Set Point) (ht : t ∈ availableEdges (cfg m))
    (hne : t ≠ spoke k) : spoke k ∩ t ⊆ endpoints (cfg m) (spoke k) ∩ endpoints (cfg m) t := by
  refine spoke_free (cfg m) (cfg_cases m) ⟨0, by omega⟩ ⟨k + 1, by omega⟩ (cc (k + 1)) (cc_pos _)
    (cc_le _ (by omega)) ?_ ?_ t ht hne
  · simp [cfg]
  · simp [cfg]

lemma sum_bound (m : ℕ) :
    (m : ℝ) / 4 * ((noncrossingGraphs (cfg m)).card : ℝ) ≤
      ∑ G ∈ noncrossingGraphs (cfg m), ∑ s ∈ G, Metric.diam s := by
  classical
  set F : Finset (Set Point) := (Finset.range m).image spoke with hF
  have hFcard : F.card = m := by
    rw [hF, Finset.card_image_of_injective _ (fun _ _ h => spoke_inj h), Finset.card_range]
  have hin : ∀ e ∈ F, ∑ G ∈ noncrossingGraphs (cfg m), (if e ∈ G then (1 / 2 : ℝ) else 0) =
      ((noncrossingGraphs (cfg m)).card : ℝ) / 4 := by
    intro e he
    rw [hF, Finset.mem_image] at he
    obtain ⟨k, hk, rfl⟩ := he
    rw [Finset.mem_range] at hk
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h1 := toggle_count (cfg m) (spoke k) (spoke_avail m k hk) (spoke_free' m k hk)
    have h2 : (2 : ℝ) * (((noncrossingGraphs (cfg m)).filter (fun G => spoke k ∈ G)).card : ℝ) =
        ((noncrossingGraphs (cfg m)).card : ℝ) := by exact_mod_cast h1
    linarith
  calc (m : ℝ) / 4 * ((noncrossingGraphs (cfg m)).card : ℝ)
      = ∑ e ∈ F, ∑ G ∈ noncrossingGraphs (cfg m), (if e ∈ G then (1 / 2 : ℝ) else 0) := by
        rw [Finset.sum_congr rfl hin, Finset.sum_const, hFcard, nsmul_eq_mul]; ring
    _ = ∑ G ∈ noncrossingGraphs (cfg m), ∑ e ∈ F, (if e ∈ G then (1 / 2 : ℝ) else 0) :=
        Finset.sum_comm
    _ ≤ ∑ G ∈ noncrossingGraphs (cfg m), ∑ s ∈ G, Metric.diam s := by
        apply Finset.sum_le_sum
        intro G hG
        rw [← Finset.sum_filter]
        calc ∑ e ∈ F.filter (fun e => e ∈ G), (1 / 2 : ℝ)
            ≤ ∑ e ∈ F.filter (fun e => e ∈ G), Metric.diam e := by
              apply Finset.sum_le_sum
              intro e he
              have he' := (Finset.mem_filter.1 he).1
              rw [hF, Finset.mem_image] at he'
              obtain ⟨k, hk, rfl⟩ := he'
              exact diam_spoke _
          _ ≤ ∑ s ∈ G, Metric.diam s :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun e he => (Finset.mem_filter.1 he).2)
                (fun _ _ _ => Metric.diam_nonneg)

end MO168327

open MO168327 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168327.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * C)
  have h1 := hC (m + 1) (cfg m) (cfg_square m)
  have hpos : (0 : ℝ) < ((OMA.S_mo_168327.noncrossingGraphs (cfg m)).card : ℝ) := by
    have : (∅ : Finset (Set OMA.S_mo_168327.Point)) ∈ OMA.S_mo_168327.noncrossingGraphs (cfg m) := by
      rw [mem_graphs]; simp
    exact_mod_cast Finset.card_pos.2 ⟨_, this⟩
  have h2 : (m : ℝ) / 4 ≤ OMA.S_mo_168327.meanTotalLength (cfg m) := by
    unfold OMA.S_mo_168327.meanTotalLength
    simp only
    rw [le_div_iff₀ hpos]
    exact sum_bound m
  linarith
