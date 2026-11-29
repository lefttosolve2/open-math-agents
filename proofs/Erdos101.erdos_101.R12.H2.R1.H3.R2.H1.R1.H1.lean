import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H1_R1
import Mathlib
namespace OMAProof88460H1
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

theorem main : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H1_R1.H1 := by
  intro α V E a b η hη hmem hinj hE
  classical
  set n := V.card with hn
  let lo : α → ℝ := fun e => min (a e) (b e)
  let hi : α → ℝ := fun e => max (a e) (b e)
  have hlohi : ∀ e ∈ E, lo e ∈ V ∧ hi e ∈ V ∧ lo e < hi e := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := hmem e he
    refine ⟨?_, ?_, ?_⟩
    · simp only [lo]; rcases min_choice (a e) (b e) with h | h <;> rw [h] <;> assumption
    · simp only [hi]; rcases max_choice (a e) (b e) with h | h <;> rw [h] <;> assumption
    · simp only [lo, hi]; exact min_lt_max.mpr h3
  set Q1 := E.filter (fun e => a e < b e) with hQ1
  set Q2 := E.filter (fun e => ¬ a e < b e) with hQ2
  have hinj1 : Set.InjOn (fun e => (lo e, hi e)) (Q1 : Set α) := by
    intro e he e' he' h
    have h1 := (Finset.mem_filter.mp he).2
    have h2 := (Finset.mem_filter.mp he').2
    simp only [lo, hi, min_eq_left h1.le, max_eq_right h1.le, min_eq_left h2.le,
      max_eq_right h2.le] at h
    exact hinj (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he').1 h
  have hinj2 : Set.InjOn (fun e => (lo e, hi e)) (Q2 : Set α) := by
    intro e he e' he' h
    have h1 := (Finset.mem_filter.mp he).2
    have h2 := (Finset.mem_filter.mp he').2
    have h1' : b e < a e := lt_of_le_of_ne (not_lt.mp h1)
      (fun h => (hmem e (Finset.mem_filter.mp he).1).2.2 h.symm)
    have h2' : b e' < a e' := lt_of_le_of_ne (not_lt.mp h2)
      (fun h => (hmem e' (Finset.mem_filter.mp he').1).2.2 h.symm)
    simp only [lo, hi, min_eq_right h1'.le, max_eq_left h1'.le, min_eq_right h2'.le,
      max_eq_left h2'.le, Prod.mk.injEq] at h
    exact hinj (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he').1
      (Prod.ext h.2 h.1)
  have hcross : ∀ t, (E.filter (fun e => lo e < t ∧ t < hi e)) =
      E.filter (fun e => min (a e) (b e) < t ∧ t < max (a e) (b e)) := fun t => rfl
  by_cases hk0 : η * (n : ℝ) < 4
  · -- small case: a single edge suffices
    rcases E.eq_empty_or_nonempty with hE0 | ⟨e, he⟩
    · refine ⟨0, ?_⟩
      have : (E.card : ℝ) = 0 := by rw [hE0]; simp
      have hn0 : η * (n : ℝ) ^ 2 ≤ 0 := by linarith
      have : (n : ℝ) ^ 2 ≤ 0 := by
        by_contra hh; push_neg at hh; nlinarith
      have : η ^ 2 / 16 * (n : ℝ) ^ 2 ≤ 0 := by
        have : (0 : ℝ) ≤ η ^ 2 / 16 := by positivity
        nlinarith
      exact this.trans (Nat.cast_nonneg _)
    · set t0 := (lo e + hi e) / 2 with ht0
      refine ⟨t0, ?_⟩
      have hlt := (hlohi e he).2.2
      have h1 : 1 ≤ (E.filter (fun x => min (a x) (b x) < t0 ∧ t0 < max (a x) (b x))).card := by
        rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
        refine ⟨e, Finset.mem_filter.mpr ⟨he, ?_, ?_⟩⟩
        · show lo e < t0; rw [ht0]; linarith
        · show t0 < hi e; rw [ht0]; linarith
      have h2 : η ^ 2 / 16 * (n : ℝ) ^ 2 ≤ 1 := by
        have hn0 : (0 : ℝ) ≤ η * n := by positivity
        have : (η * n) ^ 2 ≤ 16 := by nlinarith
        nlinarith
      exact h2.trans (by exact_mod_cast h1)
  push_neg at hk0
  have hnpos : (0 : ℝ) < n := by
    by_contra hh; push_neg at hh; nlinarith
  set k := ⌊η * (n : ℝ) / 4⌋₊ with hk
  have hk1 : (k : ℝ) ≤ η * n / 4 := Nat.floor_le (by positivity)
  have hk2 : η * n / 4 - 1 < (k : ℝ) := by
    have := Nat.lt_floor_add_one (η * (n : ℝ) / 4); linarith
  have hkpos : 1 ≤ (k : ℝ) := by
    have : 1 ≤ k := Nat.le_floor (by norm_num; linarith)
    exact_mod_cast this
  have hk8 : η * n / 8 ≤ (k : ℝ) := by
    by_cases h8 : 8 ≤ η * (n : ℝ)
    · linarith
    · push_neg at h8; linarith
  have hs1 := pair_small Q1 V lo hi k (fun e he => hlohi e (Finset.mem_filter.mp he).1) hinj1
  have hs2 := pair_small Q2 V lo hi k (fun e he => hlohi e (Finset.mem_filter.mp he).1) hinj2
  have hsmall : (E.filter (fun e => (V.filter (fun v => lo e < v ∧ v < hi e)).card < k)).card
      ≤ n * k + n * k := by
    refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le _ _).trans (Nat.add_le_add hs1 hs2))
    intro e he
    obtain ⟨heE, hg⟩ := Finset.mem_filter.mp he
    by_cases hab : a e < b e
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heE, hab⟩, hg⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heE, hab⟩, hg⟩)
  set G := E.filter (fun e => ¬ (V.filter (fun v => lo e < v ∧ v < hi e)).card < k) with hG
  have hsplit := Finset.card_filter_add_card_filter_not (s := E)
    (p := fun e => (V.filter (fun v => lo e < v ∧ v < hi e)).card < k)
  have hGcard : η * (n : ℝ) ^ 2 / 2 ≤ G.card := by
    have h1 : ((E.filter (fun e => (V.filter (fun v => lo e < v ∧ v < hi e)).card < k)).card : ℝ)
        ≤ n * k + n * k := by exact_mod_cast hsmall
    have h2 : ((E.filter (fun e => (V.filter (fun v => lo e < v ∧ v < hi e)).card < k)).card : ℝ)
        + G.card = E.card := by exact_mod_cast hsplit
    have h3 : (n : ℝ) * k ≤ n * (η * n / 4) := mul_le_mul_of_nonneg_left hk1 hnpos.le
    nlinarith
  have hswap : ∑ e ∈ G, (V.filter (fun v => lo e < v ∧ v < hi e)).card =
      ∑ v ∈ V, (G.filter (fun e => lo e < v ∧ v < hi e)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : G.card * k ≤ ∑ e ∈ G, (V.filter (fun v => lo e < v ∧ v < hi e)).card := by
    have := Finset.card_nsmul_le_sum G (fun e => (V.filter (fun v => lo e < v ∧ v < hi e)).card) k
      (fun e he => not_lt.mp (Finset.mem_filter.mp he).2)
    simpa [smul_eq_mul] using this
  rw [hswap] at hlow
  have hVne : V.Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast hnpos
  have hsumle : ∑ v ∈ V, ((G.card : ℝ) * k / n) ≤
      ∑ v ∈ V, ((G.filter (fun e => lo e < v ∧ v < hi e)).card : ℝ) := by
    rw [Finset.sum_const, ← hn, nsmul_eq_mul]
    have : ((G.card * k : ℕ) : ℝ) ≤
        ((∑ v ∈ V, (G.filter (fun e => lo e < v ∧ v < hi e)).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hlow
    push_cast at this
    rw [mul_div_cancel₀ _ hnpos.ne']
    exact this
  obtain ⟨v, -, hv⟩ := Finset.exists_le_of_sum_le hVne hsumle
  refine ⟨v, ?_⟩
  have e1 : (η * n ^ 2 / 2) * (η * n / 8) ≤ (G.card : ℝ) * k :=
    mul_le_mul hGcard hk8 (by positivity) (by positivity)
  have e2 : η ^ 2 / 16 * (n : ℝ) ^ 2 = (η * n ^ 2 / 2) * (η * n / 8) / n := by
    field_simp; ring
  have hsubG : G.filter (fun e => lo e < v ∧ v < hi e) ⊆
      E.filter (fun e => min (a e) (b e) < v ∧ v < max (a e) (b e)) :=
    fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,
      (Finset.mem_filter.mp he).2⟩
  have hcard : ((G.filter (fun e => lo e < v ∧ v < hi e)).card : ℝ) ≤
      (E.filter (fun e => min (a e) (b e) < v ∧ v < max (a e) (b e))).card := by
    exact_mod_cast Finset.card_le_card hsubG
  rw [e2]
  calc (η * n ^ 2 / 2) * (η * n / 8) / n ≤ (G.card : ℝ) * k / n :=
        div_le_div_of_nonneg_right e1 hnpos.le
    _ ≤ _ := hv
    _ ≤ _ := hcard

end OMAProof88460H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H1_R1.H1 := OMAProof88460H1.main
