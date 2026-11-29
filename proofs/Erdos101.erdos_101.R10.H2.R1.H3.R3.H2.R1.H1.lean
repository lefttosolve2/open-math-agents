import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R3_H2_R1
import Mathlib
namespace OMAProof88399H1
open EuclideanGeometry
open scoped Classical
lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma few_small (V : Finset ℝ) (k : ℕ) (y : ℝ) :
    (V.filter (fun z => y < z ∧ (V.filter (fun v => y < v ∧ v < z)).card < k)).card ≤ k := by
  have key : ∀ z z' : ℝ, z ∈ V → y < z → z < z' →
      (V.filter (fun v => y < v ∧ v < z)).card < (V.filter (fun v => y < v ∧ v < z')).card := by
    intro z z' hzV hyz hlt
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨z, ?_, ?_⟩
    · intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.1, lt_trans hw.2.2 hlt⟩
    · simp only [Finset.mem_filter]; exact ⟨hzV, hyz, hlt⟩
    · simp
  have h := Finset.card_le_card_of_injOn
    (s := V.filter (fun z => y < z ∧ (V.filter (fun v => y < v ∧ v < z)).card < k))
    (t := Finset.range k) (fun z => (V.filter (fun v => y < v ∧ v < z)).card) ?_ ?_
  · simpa using h
  · intro z hz
    have := (Finset.mem_filter.mp hz).2.2
    simpa using this
  · intro z hz z' hz' he
    have hz1 := Finset.mem_filter.mp hz
    have hz1' := Finset.mem_filter.mp hz'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd he (ne_of_lt (key z z' hz1.1 hz1.2.1 hlt))
    · exact absurd he (ne_of_gt (key z' z hz1'.1 hz1'.2.1 hlt))

lemma pair_small {ι : Type*} (Q : Finset ι) (V : Finset ℝ) (lo hi : ι → ℝ) (k : ℕ)
    (hmem : ∀ q ∈ Q, lo q ∈ V ∧ hi q ∈ V ∧ lo q < hi q)
    (hinj : Set.InjOn (fun q => (lo q, hi q)) (Q : Set ι)) :
    (Q.filter (fun q => (V.filter (fun v => lo q < v ∧ v < hi q)).card < k)).card ≤ V.card * k := by
  calc _ ≤ ((V ×ˢ V).filter (fun yz : ℝ × ℝ => yz.1 < yz.2 ∧
          (V.filter (fun v => yz.1 < v ∧ v < yz.2)).card < k)).card := by
        apply Finset.card_le_card_of_injOn (fun q => (lo q, hi q))
        · intro q hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
          obtain ⟨a, b, c⟩ := hmem q hq1
          show (lo q, hi q) ∈ (V ×ˢ V).filter _
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a, b⟩, c, hq2⟩
        · exact hinj.mono (fun q hq => (Finset.mem_filter.mp hq).1)
    _ = ∑ y ∈ V, (V.filter (fun z => y < z ∧ (V.filter (fun v => y < v ∧ v < z)).card < k)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro y _
        rw [Finset.card_filter]
    _ ≤ ∑ y ∈ V, k := Finset.sum_le_sum (fun y _ => few_small V k y)
    _ = V.card * k := by rw [Finset.sum_const, smul_eq_mul]

lemma sweep {ι : Type*} (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) (hn : 12 ≤ ρ * n)
    (Q : Finset ι) (V : Finset ℝ) (hV : V.card ≤ n) (x0 x1 x2 x3 : ι → ℝ)
    (hmem : ∀ q ∈ Q, x0 q ∈ V ∧ x1 q ∈ V ∧ x2 q ∈ V ∧ x3 q ∈ V ∧
      x0 q < x1 q ∧ x1 q < x2 q ∧ x2 q < x3 q)
    (h01 : Set.InjOn (fun q => (x0 q, x1 q)) (Q : Set ι))
    (h12 : Set.InjOn (fun q => (x1 q, x2 q)) (Q : Set ι))
    (h23 : Set.InjOn (fun q => (x2 q, x3 q)) (Q : Set ι))
    (hQ : ρ * (n : ℝ) ^ 2 ≤ Q.card) :
    ∃ a b c : ℝ, ρ ^ 4 / 3456 * (n : ℝ) ^ 2 ≤
      ((Q.filter (fun q => x0 q < a ∧ a < x1 q ∧ x1 q < b ∧ b < x2 q ∧
        x2 q < c ∧ c < x3 q)).card : ℝ) := by
  classical
  have hnpos : (0 : ℝ) < n := by
    by_contra h; push_neg at h; nlinarith
  set k := ⌊ρ * n / 6⌋₊ with hk
  have hk1 : ρ * n / 12 ≤ (k : ℝ) := by
    have := Nat.lt_floor_add_one (ρ * n / 6)
    rw [← hk] at this; linarith
  have hk2 : (k : ℝ) ≤ ρ * n / 6 := Nat.floor_le (by positivity)
  let g0 := fun q => (V.filter (fun v => x0 q < v ∧ v < x1 q)).card
  let g1 := fun q => (V.filter (fun v => x1 q < v ∧ v < x2 q)).card
  let g2 := fun q => (V.filter (fun v => x2 q < v ∧ v < x3 q)).card
  let Qg := Q.filter (fun q => k ≤ g0 q ∧ k ≤ g1 q ∧ k ≤ g2 q)
  have hB0 : (Q.filter (fun q => g0 q < k)).card ≤ V.card * k :=
    pair_small Q V x0 x1 k (fun q hq => ⟨(hmem q hq).1, (hmem q hq).2.1, (hmem q hq).2.2.2.2.1⟩) h01
  have hB1 : (Q.filter (fun q => g1 q < k)).card ≤ V.card * k :=
    pair_small Q V x1 x2 k (fun q hq => ⟨(hmem q hq).2.1, (hmem q hq).2.2.1,
      (hmem q hq).2.2.2.2.2.1⟩) h12
  have hB2 : (Q.filter (fun q => g2 q < k)).card ≤ V.card * k :=
    pair_small Q V x2 x3 k (fun q hq => ⟨(hmem q hq).2.2.1, (hmem q hq).2.2.2.1,
      (hmem q hq).2.2.2.2.2.2⟩) h23
  have hcov : Q ⊆ Qg ∪ (Q.filter (fun q => g0 q < k)) ∪ (Q.filter (fun q => g1 q < k)) ∪
      (Q.filter (fun q => g2 q < k)) := by
    intro q hq
    simp only [Finset.mem_union, Finset.mem_filter, Qg]
    by_cases a : k ≤ g0 q
    · by_cases b : k ≤ g1 q
      · by_cases c : k ≤ g2 q
        · exact Or.inl (Or.inl (Or.inl ⟨hq, a, b, c⟩))
        · exact Or.inr ⟨hq, by omega⟩
      · exact Or.inl (Or.inr ⟨hq, by omega⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨hq, by omega⟩))
  have hcard : Q.card ≤ Qg.card + 3 * (V.card * k) := by
    have h := Finset.card_le_card hcov
    have u1 := Finset.card_union_le (Qg ∪ Q.filter (fun q => g0 q < k) ∪
      Q.filter (fun q => g1 q < k)) (Q.filter (fun q => g2 q < k))
    have u2 := Finset.card_union_le (Qg ∪ Q.filter (fun q => g0 q < k))
      (Q.filter (fun q => g1 q < k))
    have u3 := Finset.card_union_le Qg (Q.filter (fun q => g0 q < k))
    omega
  have hQg : ρ * (n : ℝ) ^ 2 / 2 ≤ (Qg.card : ℝ) := by
    have hc : (Q.card : ℝ) ≤ Qg.card + 3 * (V.card * k) := by exact_mod_cast hcard
    have hVk : (V.card : ℝ) * k ≤ n * (ρ * n / 6) :=
      mul_le_mul (by exact_mod_cast hV) hk2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith
  let P : ι → ℝ × ℝ × ℝ → Prop := fun q t => x0 q < t.1 ∧ t.1 < x1 q ∧ x1 q < t.2.1 ∧
    t.2.1 < x2 q ∧ x2 q < t.2.2 ∧ t.2.2 < x3 q
  have hsum : ∑ t ∈ V ×ˢ V ×ˢ V, (Qg.filter (fun q => P q t)).card =
      ∑ q ∈ Qg, ((V ×ˢ V ×ˢ V).filter (fun t => P q t)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : ∀ q ∈ Qg, k ^ 3 ≤ ((V ×ˢ V ×ˢ V).filter (fun t => P q t)).card := by
    intro q hq
    obtain ⟨-, a, b, c⟩ := Finset.mem_filter.mp hq
    have e : (V ×ˢ V ×ˢ V).filter (fun t => P q t) =
        (V.filter (fun v => x0 q < v ∧ v < x1 q)) ×ˢ (V.filter (fun v => x1 q < v ∧ v < x2 q)) ×ˢ
          (V.filter (fun v => x2 q < v ∧ v < x3 q)) := by
      ext ⟨t1, t2, t3⟩
      simp only [Finset.mem_filter, Finset.mem_product, P]
      tauto
    rw [e, Finset.card_product, Finset.card_product]
    calc k ^ 3 = k * (k * k) := by ring
      _ ≤ _ := Nat.mul_le_mul a (Nat.mul_le_mul b c)
  have hS : Qg.card * k ^ 3 ≤ ∑ t ∈ V ×ˢ V ×ˢ V, (Qg.filter (fun q => P q t)).card := by
    rw [hsum]
    calc Qg.card * k ^ 3 = ∑ q ∈ Qg, k ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hlow
  have hQpos : 0 < Q.card := by
    have : (0 : ℝ) < Q.card := lt_of_lt_of_le (by positivity) hQ
    exact_mod_cast this
  obtain ⟨q0, hq0⟩ := Finset.card_pos.mp hQpos
  have hVne : (V ×ˢ V ×ˢ V).Nonempty := ⟨(x0 q0, x0 q0, x0 q0), by
    simp only [Finset.mem_product]; exact ⟨(hmem q0 hq0).1, (hmem q0 hq0).1, (hmem q0 hq0).1⟩⟩
  have hVpos : (0 : ℝ) < V.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, (hmem q0 hq0).1⟩
  have hV3 : (V.card : ℝ) ^ 3 ≠ 0 := by positivity
  obtain ⟨t, -, hge⟩ := Finset.exists_le_of_sum_le hVne
    (f := fun _ => ((Qg.card : ℝ) * (k : ℝ) ^ 3) / (V.card : ℝ) ^ 3)
    (g := fun t => ((Qg.filter (fun q => P q t)).card : ℝ)) (by
      rw [Finset.sum_const, Finset.card_product, Finset.card_product, nsmul_eq_mul]
      have e : ((V.card * (V.card * V.card) : ℕ) : ℝ) *
          (((Qg.card : ℝ) * (k : ℝ) ^ 3) / (V.card : ℝ) ^ 3) = (Qg.card : ℝ) * (k : ℝ) ^ 3 := by
        push_cast
        rw [mul_div_assoc', div_eq_iff hV3]; ring
      rw [e]
      exact_mod_cast hS)
  refine ⟨t.1, t.2.1, t.2.2, ?_⟩
  have hsub : (Qg.filter (fun q => P q t)).card ≤ (Q.filter (fun q => x0 q < t.1 ∧ t.1 < x1 q ∧
      x1 q < t.2.1 ∧ t.2.1 < x2 q ∧ x2 q < t.2.2 ∧ t.2.2 < x3 q)).card := by
    apply Finset.card_le_card
    intro q hq
    simp only [Finset.mem_filter, Qg, P] at hq ⊢
    exact ⟨hq.1.1, hq.2⟩
  have h1 : ((Qg.card : ℝ) * (k : ℝ) ^ 3) / (V.card : ℝ) ^ 3 ≤
      ((Q.filter (fun q => x0 q < t.1 ∧ t.1 < x1 q ∧
      x1 q < t.2.1 ∧ t.2.1 < x2 q ∧ x2 q < t.2.2 ∧ t.2.2 < x3 q)).card : ℝ) :=
    le_trans hge (by exact_mod_cast hsub)
  have h2 : ρ ^ 4 / 3456 * (n : ℝ) ^ 2 ≤ ((Qg.card : ℝ) * (k : ℝ) ^ 3) / (V.card : ℝ) ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    have hVn : (V.card : ℝ) ≤ n := by exact_mod_cast hV
    have hV3' : (V.card : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hVn 3
    have hk3 : (ρ * n / 12) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hk1 3
    calc ρ ^ 4 / 3456 * (n : ℝ) ^ 2 * (V.card : ℝ) ^ 3
        ≤ ρ ^ 4 / 3456 * (n : ℝ) ^ 2 * (n : ℝ) ^ 3 := by gcongr
      _ = (ρ * n ^ 2 / 2) * (ρ * n / 12) ^ 3 := by ring
      _ ≤ Qg.card * k ^ 3 := mul_le_mul hQg hk3 (by positivity) (Nat.cast_nonneg _)
  linarith

lemma canon_unique {n m : Fin 3 → ℝ}
    (hn : n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1)))
    (hm : m 0 ^ 2 + m 1 ^ 2 = 1 ∧ (0 < m 0 ∨ (m 0 = 0 ∧ 0 < m 1)))
    {p q : Fin 2 → ℝ} (hpq : p ≠ q)
    (h1 : n 0 * p 0 + n 1 * p 1 + n 2 = 0) (h2 : n 0 * q 0 + n 1 * q 1 + n 2 = 0)
    (h3 : m 0 * p 0 + m 1 * p 1 + m 2 = 0) (h4 : m 0 * q 0 + m 1 * q 1 + m 2 = 0) : n = m := by
  set d0 := q 0 - p 0
  set d1 := q 1 - p 1
  have o1 : n 0 * d0 + n 1 * d1 = 0 := by simp only [d0, d1]; linarith
  have o2 : m 0 * d0 + m 1 * d1 = 0 := by simp only [d0, d1]; linarith
  have hd : d0 ≠ 0 ∨ d1 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hpq
    funext i; fin_cases i
    · show p 0 = q 0; have := h.1; simp only [d0] at this; linarith
    · show p 1 = q 1; have := h.2; simp only [d1] at this; linarith
  have hc0 : (n 0 * m 1 - n 1 * m 0) * d0 = 0 := by linear_combination m 1 * o1 - n 1 * o2
  have hc1 : (n 0 * m 1 - n 1 * m 0) * d1 = 0 := by linear_combination (-m 0) * o1 + n 0 * o2
  have hcross : n 0 * m 1 - n 1 * m 0 = 0 := by
    rcases hd with hd | hd
    · exact (mul_eq_zero.mp hc0).resolve_right hd
    · exact (mul_eq_zero.mp hc1).resolve_right hd
  have hid : (n 0 * m 0 + n 1 * m 1) ^ 2 + (n 0 * m 1 - n 1 * m 0) ^ 2 =
      (n 0 ^ 2 + n 1 ^ 2) * (m 0 ^ 2 + m 1 ^ 2) := by ring
  rw [hcross, hn.1, hm.1] at hid
  have hdot : (n 0 * m 0 + n 1 * m 1 - 1) * (n 0 * m 0 + n 1 * m 1 + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hdot with h | h
  · have hs : (n 0 - m 0) ^ 2 + (n 1 - m 1) ^ 2 = 0 := by linear_combination hn.1 + hm.1 - 2 * h
    have e0 : n 0 = m 0 := by nlinarith [sq_nonneg (n 0 - m 0), sq_nonneg (n 1 - m 1)]
    have e1 : n 1 = m 1 := by nlinarith [sq_nonneg (n 0 - m 0), sq_nonneg (n 1 - m 1)]
    have e2 : n 2 = m 2 := by rw [e0, e1] at h1; linarith
    funext i; fin_cases i
    · exact e0
    · exact e1
    · exact e2
  · exfalso
    have hs : (n 0 + m 0) ^ 2 + (n 1 + m 1) ^ 2 = 0 := by linear_combination hn.1 + hm.1 + 2 * h
    have s0 : (n 0 + m 0) ^ 2 = 0 := by
      have := sq_nonneg (n 0 + m 0); have := sq_nonneg (n 1 + m 1); linarith
    have s1 : (n 1 + m 1) ^ 2 = 0 := by
      have := sq_nonneg (n 0 + m 0); have := sq_nonneg (n 1 + m 1); linarith
    have e0 : m 0 = - n 0 := by have := pow_eq_zero_iff two_ne_zero |>.mp s0; linarith
    have e1 : m 1 = - n 1 := by have := pow_eq_zero_iff two_ne_zero |>.mp s1; linarith
    rcases hn.2 with h0 | ⟨h0, h0'⟩ <;> rcases hm.2 with g0 | ⟨g0, g0'⟩
    · linarith
    · linarith
    · linarith
    · linarith

theorem main : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R3_H2_R1.H1 := by
  intro ε hε
  refine ⟨ε ^ 4 / 3456, by positivity, ⌈12 / ε⌉₊ + 1, ?_⟩
  intro P C hM hC hCcard
  classical
  -- generic projection
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ ((P ×ˢ P).filter (fun pq => pq.1 1 ≠ pq.2 1)).image
      (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)) := Infinite.exists_notMem_finset _
  let pr : (Fin 2 → ℝ) → ℝ := fun x => x 0 + t * x 1
  have hpinj : Set.InjOn pr (P : Set (Fin 2 → ℝ)) := by
    intro p hp q hq h
    simp only [pr] at h
    by_cases h1 : p 1 = q 1
    · have h0 : p 0 = q 0 := by rw [h1] at h; linarith
      funext i; fin_cases i
      · exact h0
      · exact h1
    · exfalso
      apply ht
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1⟩, ?_⟩
      simp only
      have hd : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
      field_simp
      linarith
  let e : (Fin 3 → ℝ) → Finset (Fin 2 → ℝ) := fun n =>
    P.filter (fun p => n 0 * p 0 + n 1 * p 1 + n 2 = 0)
  have hAcard : ∀ n ∈ C, ((e n).image pr).card = 4 := by
    intro n hn
    rw [Finset.card_image_of_injOn (fun a ha b hb h => hpinj (Finset.mem_filter.mp ha).1
      (Finset.mem_filter.mp hb).1 h)]
    exact (hC n hn).2
  let xs : Fin 4 → (Fin 3 → ℝ) → ℝ := fun i n =>
    if hl : ((e n).image pr).card = 4 then ((e n).image pr).orderEmbOfFin hl i else 0
  have hx : ∀ n (hn : n ∈ C), ∀ i, xs i n = ((e n).image pr).orderEmbOfFin (hAcard n hn) i := by
    intro n hn i
    simp only [xs, dif_pos (hAcard n hn)]
  have hxlt : ∀ n ∈ C, ∀ i j : Fin 4, i < j → xs i n < xs j n := by
    intro n hn i j hij; rw [hx n hn, hx n hn]
    exact (Finset.orderEmbOfFin _ _).strictMono hij
  let pt : Fin 4 → (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun i n =>
    if h : ∃ z ∈ e n, pr z = xs i n then h.choose else 0
  have hpt : ∀ n ∈ C, ∀ i, pt i n ∈ P ∧ (n 0 * pt i n 0 + n 1 * pt i n 1 + n 2 = 0) ∧
      pr (pt i n) = xs i n := by
    intro n hn i
    have hm : xs i n ∈ (e n).image pr := by
      rw [hx n hn i]; exact Finset.orderEmbOfFin_mem _ _ _
    have h : ∃ z ∈ e n, pr z = xs i n := Finset.mem_image.mp hm
    simp only [pt, dif_pos h]
    obtain ⟨h1, h2⟩ := h.choose_spec
    exact ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h1).2, h2⟩
  have hptne : ∀ n ∈ C, ∀ i j : Fin 4, i < j → pt i n ≠ pt j n := by
    intro n hn i j hij h
    have := hxlt n hn i j hij
    rw [← (hpt n hn i).2.2, ← (hpt n hn j).2.2, h] at this
    exact lt_irrefl _ this
  have hpair : ∀ i j : Fin 4, i < j →
      Set.InjOn (fun n => (xs i n, xs j n)) (C : Set (Fin 3 → ℝ)) := by
    intro i j hij n hn n' hn' heq
    have hn1 : n ∈ C := hn
    have hn1' : n' ∈ C := hn'
    simp only [Prod.mk.injEq] at heq
    have e1 : pt i n = pt i n' := hpinj (hpt n hn1 i).1 (hpt n' hn1' i).1
      (by rw [(hpt n hn1 i).2.2, (hpt n' hn1' i).2.2, heq.1])
    have e2 : pt j n = pt j n' := hpinj (hpt n hn1 j).1 (hpt n' hn1' j).1
      (by rw [(hpt n hn1 j).2.2, (hpt n' hn1' j).2.2, heq.2])
    have h3 := (hpt n' hn1' i).2.1
    have h4 := (hpt n' hn1' j).2.1
    rw [← e1] at h3; rw [← e2] at h4
    exact canon_unique (hC n hn1).1 (hC n' hn1').1 (hptne n hn1 i j hij)
      (hpt n hn1 i).2.1 (hpt n hn1 j).2.1 h3 h4
  have hn12 : 12 ≤ ε * (P.card : ℝ) := by
    have h1 : (12 / ε : ℝ) ≤ ⌈12 / ε⌉₊ := Nat.le_ceil _
    have h2 : ((⌈12 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ P.card := by exact_mod_cast hM
    push_cast at h2
    have : 12 / ε ≤ P.card := by linarith
    rwa [div_le_iff₀ hε, mul_comm] at this
  have hsubV : ∀ n ∈ C, ∀ i, xs i n ∈ P.image pr := fun n hn i => by
    rw [← (hpt n hn i).2.2]; exact Finset.mem_image_of_mem _ (hpt n hn i).1
  obtain ⟨a, b, c, habc⟩ := sweep ε hε P.card hn12 C (P.image pr) Finset.card_image_le
    (xs 0) (xs 1) (xs 2) (xs 3)
    (fun n hn => ⟨hsubV n hn 0, hsubV n hn 1, hsubV n hn 2, hsubV n hn 3,
      hxlt n hn 0 1 (by decide), hxlt n hn 1 2 (by decide), hxlt n hn 2 3 (by decide)⟩)
    (hpair 0 1 (by decide)) (hpair 1 2 (by decide)) (hpair 2 3 (by decide)) hCcard
  refine ⟨C.filter (fun n => xs 0 n < a ∧ a < xs 1 n ∧ xs 1 n < b ∧ b < xs 2 n ∧
    xs 2 n < c ∧ c < xs 3 n), t, a, b, c, Finset.filter_subset _ _, habc, ?_⟩
  intro n hn
  obtain ⟨hnC, s0, s1, s2, s3, s4, s5⟩ := Finset.mem_filter.mp hn
  refine ⟨pt 0 n, (hpt n hnC 0).1, pt 1 n, (hpt n hnC 1).1, pt 2 n, (hpt n hnC 2).1,
    pt 3 n, (hpt n hnC 3).1, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (hpt n hnC 0).2.1
    · exact (hpt n hnC 1).2.1
    · exact (hpt n hnC 2).2.1
    · exact (hpt n hnC 3).2.1
  · have q0 := (hpt n hnC 0).2.2
    have q1 := (hpt n hnC 1).2.2
    have q2 := (hpt n hnC 2).2.2
    have q3 := (hpt n hnC 3).2.2
    simp only [pr] at q0 q1 q2 q3
    rw [q0, q1, q2, q3]
    exact ⟨s0, s1, s2, s3, s4, s5⟩

end OMAProof88399H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R3_H2_R1.H1 := OMAProof88399H1.main
