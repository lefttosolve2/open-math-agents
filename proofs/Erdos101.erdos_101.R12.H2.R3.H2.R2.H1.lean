import OMAReductions.R_Erdos101_erdos_101_R12_H2_R3_H2_R2
import Mathlib
namespace OMAProof89957H1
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

lemma two_common {a b : ℝ²} {F G : Finset ℝ²} (hab : a ≠ b) (ha : a ∈ F ∩ G) (hb : b ∈ F ∩ G) :
    2 ≤ (F ∩ G).card := by
  have hs : ({a, b} : Finset ℝ²) ⊆ F ∩ G := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · rw [Finset.mem_singleton.mp hx]; exact hb
  calc 2 = ({a, b} : Finset ℝ²).card := (Finset.card_pair hab).symm
    _ ≤ _ := Finset.card_le_card hs

theorem main : OMA.R_Erdos101_erdos_101_R12_H2_R3_H2_R2.H1 := by
  intro ρ hρ
  refine ⟨(ρ / 2) ^ 4 / 3456, by positivity, ⌈24 / ρ⌉₊ + 1, ?_⟩
  intro P0 P1 P2 P3 Q U hM d01 d02 d03 d12 d13 d23 hQ hlin hcard
  classical
  have hU0 : P0 ⊆ U := by intro x hx; simp [U, hx]
  have hU1 : P1 ⊆ U := by intro x hx; simp [U, hx]
  have hU2 : P2 ⊆ U := by intro x hx; simp [U, hx]
  have hU3 : P3 ⊆ U := by intro x hx; simp [U, hx]
  obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset
    (((U ×ˢ U).filter (fun pq : ℝ² × ℝ² => pq.1 1 ≠ pq.2 1)).image
      (fun pq : ℝ² × ℝ² => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)))
  have hinjU : ∀ p ∈ U, ∀ q ∈ U, p 0 + lam * p 1 = q 0 + lam * q 1 → p = q := by
    intro p hp q hq he
    by_cases h1 : p 1 = q 1
    · exact r2_ext (by rw [h1] at he; linarith) h1
    · exfalso; apply hlam
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1⟩, ?_⟩
      have hd : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
      show -(p 0 - q 0) / (p 1 - q 1) = lam
      rw [div_eq_iff hd]
      linear_combination -1 * he
  have hpair : ∀ q ∈ Q, ∀ r ∈ Q, ∀ a b : ℝ², a ≠ b →
      a ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) → b ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) →
      a ∈ ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²) → b ∈ ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²) →
      q = r := fun q hq r hr a b hab ha hb ha' hb' =>
    hlin q hq r hr (two_common hab (Finset.mem_inter.mpr ⟨ha, ha'⟩) (Finset.mem_inter.mpr ⟨hb, hb'⟩))
  have hn24 : 24 < ρ * (U.card : ℝ) := by
    have h1 : (24 / ρ : ℝ) ≤ ⌈24 / ρ⌉₊ := Nat.le_ceil _
    have h2 : ((⌈24 / ρ⌉₊ + 1 : ℕ) : ℝ) ≤ U.card := by exact_mod_cast hM
    push_cast at h2
    have : 24 / ρ < U.card := by linarith
    rwa [div_lt_iff₀ hρ, mul_comm] at this
  let fs : ℝ → ℝ² → ℝ := fun s p => s * p 0 + s * lam * p 1
  have key : ∀ s : ℝ, s ≠ 0 →
      (ρ / 2) * (U.card : ℝ) ^ 2 ≤ (Q.filter (fun q => fs s q.1 < fs s q.2.2.2)).card →
      ∃ T ⊆ Q, (ρ / 2) ^ 4 / 3456 * (U.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ u v a b c : ℝ, ∀ q ∈ T,
          let f := fun p : ℝ² => u * p 0 + v * p 1
          f q.1 < a ∧ a < f q.2.1 ∧ f q.2.1 < b ∧
          b < f q.2.2.1 ∧ f q.2.2.1 < c ∧ c < f q.2.2.2 := by
    intro s hs hQs
    have hfs : ∀ p ∈ U, ∀ p' ∈ U, fs s p = fs s p' → p = p' := by
      intro p hp p' hp' he
      apply hinjU p hp p' hp'
      have he' : s * (p 0 + lam * p 1) = s * (p' 0 + lam * p' 1) := by
        simp only [fs] at he; linear_combination he
      exact mul_left_cancel₀ hs he'
    have hlin1 : ∀ (a b : ℝ²) (t : ℝ), fs s ((1 - t) • a + t • b) = (1 - t) * fs s a + t * fs s b := by
      intro a b t
      simp only [fs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    set Qs := Q.filter (fun q => fs s q.1 < fs s q.2.2.2) with hQsdef
    have hmemQ : ∀ q ∈ Qs, q ∈ Q := fun q hq => (Finset.mem_filter.mp hq).1
    have hmemS : ∀ q ∈ Qs, fs s q.1 ∈ U.image (fs s) ∧ fs s q.2.1 ∈ U.image (fs s) ∧
        fs s q.2.2.1 ∈ U.image (fs s) ∧ fs s q.2.2.2 ∈ U.image (fs s) ∧
        fs s q.1 < fs s q.2.1 ∧ fs s q.2.1 < fs s q.2.2.1 ∧ fs s q.2.2.1 < fs s q.2.2.2 := by
      intro q hq
      have hqQ := hmemQ q hq
      have hAD := (Finset.mem_filter.mp hq).2
      obtain ⟨h0, h1, h2, h3, t1, t2, ht1, ht12, ht2, e1, e2⟩ := hQ q hqQ
      have f1 : fs s q.2.1 = (1 - t1) * fs s q.1 + t1 * fs s q.2.2.2 := by rw [e1]; exact hlin1 _ _ _
      have f2 : fs s q.2.2.1 = (1 - t2) * fs s q.1 + t2 * fs s q.2.2.2 := by rw [e2]; exact hlin1 _ _ _
      have hD : 0 < fs s q.2.2.2 - fs s q.1 := sub_pos.mpr hAD
      refine ⟨Finset.mem_image_of_mem _ (hU0 h0), Finset.mem_image_of_mem _ (hU1 h1),
        Finset.mem_image_of_mem _ (hU2 h2), Finset.mem_image_of_mem _ (hU3 h3), ?_, ?_, ?_⟩
      · show fs s q.1 < fs s q.2.1
        nlinarith [mul_pos ht1 hD]
      · show fs s q.2.1 < fs s q.2.2.1
        nlinarith [mul_pos (sub_pos.mpr ht12) hD]
      · show fs s q.2.2.1 < fs s q.2.2.2
        nlinarith [mul_pos (sub_pos.mpr ht2) hD]
    have i01 : Set.InjOn (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (fs s q.1, fs s q.2.1)) (Qs : Set (ℝ² × ℝ² × ℝ² × ℝ²)) := by
      intro q hq r hr he
      simp only [Prod.mk.injEq] at he
      have hq' := hmemQ q hq; have hr' := hmemQ r hr
      obtain ⟨q0, q1, q2, q3, -⟩ := hQ q hq'
      obtain ⟨r0, r1, r2, r3, -⟩ := hQ r hr'
      have e0 := hfs _ (hU0 q0) _ (hU0 r0) he.1
      have e1 := hfs _ (hU1 q1) _ (hU1 r1) he.2
      have hne : q.1 ≠ q.2.1 := fun h => Finset.disjoint_left.mp d01 q0 (h ▸ q1)
      exact hpair q hq' r hr' q.1 q.2.1 hne (by simp) (by simp) (by rw [e0]; simp) (by rw [e1]; simp)
    have i12 : Set.InjOn (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (fs s q.2.1, fs s q.2.2.1)) (Qs : Set (ℝ² × ℝ² × ℝ² × ℝ²)) := by
      intro q hq r hr he
      simp only [Prod.mk.injEq] at he
      have hq' := hmemQ q hq; have hr' := hmemQ r hr
      obtain ⟨q0, q1, q2, q3, -⟩ := hQ q hq'
      obtain ⟨r0, r1, r2, r3, -⟩ := hQ r hr'
      have e0 := hfs _ (hU1 q1) _ (hU1 r1) he.1
      have e1 := hfs _ (hU2 q2) _ (hU2 r2) he.2
      have hne : q.2.1 ≠ q.2.2.1 := fun h => Finset.disjoint_left.mp d12 q1 (h ▸ q2)
      exact hpair q hq' r hr' q.2.1 q.2.2.1 hne (by simp) (by simp) (by rw [e0]; simp) (by rw [e1]; simp)
    have i23 : Set.InjOn (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (fs s q.2.2.1, fs s q.2.2.2)) (Qs : Set (ℝ² × ℝ² × ℝ² × ℝ²)) := by
      intro q hq r hr he
      simp only [Prod.mk.injEq] at he
      have hq' := hmemQ q hq; have hr' := hmemQ r hr
      obtain ⟨q0, q1, q2, q3, -⟩ := hQ q hq'
      obtain ⟨r0, r1, r2, r3, -⟩ := hQ r hr'
      have e0 := hfs _ (hU2 q2) _ (hU2 r2) he.1
      have e1 := hfs _ (hU3 q3) _ (hU3 r3) he.2
      have hne : q.2.2.1 ≠ q.2.2.2 := fun h => Finset.disjoint_left.mp d23 q2 (h ▸ q3)
      exact hpair q hq' r hr' q.2.2.1 q.2.2.2 hne (by simp) (by simp) (by rw [e0]; simp) (by rw [e1]; simp)
    obtain ⟨a, b, c, habc⟩ := sweep (ρ / 2) (by positivity) U.card (by linarith) Qs (U.image (fs s))
      Finset.card_image_le (fun q => fs s q.1) (fun q => fs s q.2.1) (fun q => fs s q.2.2.1)
      (fun q => fs s q.2.2.2) hmemS i01 i12 i23 hQs
    refine ⟨Qs.filter (fun q => fs s q.1 < a ∧ a < fs s q.2.1 ∧ fs s q.2.1 < b ∧ b < fs s q.2.2.1 ∧
        fs s q.2.2.1 < c ∧ c < fs s q.2.2.2), (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
        habc, s, s * lam, a, b, c, ?_⟩
    intro q hq
    exact (Finset.mem_filter.mp hq).2
  -- sign choice
  have hcov : Q ⊆ Q.filter (fun q => fs 1 q.1 < fs 1 q.2.2.2) ∪
      Q.filter (fun q => fs (-1) q.1 < fs (-1) q.2.2.2) := by
    intro q hq
    obtain ⟨h0, -, -, h3, -⟩ := hQ q hq
    have hne : q.1 ≠ q.2.2.2 := fun h => Finset.disjoint_left.mp d03 h0 (h ▸ h3)
    have hA : q.1 0 + lam * q.1 1 ≠ q.2.2.2 0 + lam * q.2.2.2 1 :=
      fun h => hne (hinjU _ (hU0 h0) _ (hU3 h3) h)
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases lt_or_gt_of_ne hA with h | h
    · left; refine ⟨hq, ?_⟩; simp only [fs]; linarith
    · right; refine ⟨hq, ?_⟩; simp only [fs]; linarith
  have hsplit := le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
  by_cases hp : (ρ / 2) * (U.card : ℝ) ^ 2 ≤ (Q.filter (fun q => fs 1 q.1 < fs 1 q.2.2.2)).card
  · exact key 1 one_ne_zero hp
  · apply key (-1) (by norm_num)
    have : (Q.card : ℝ) ≤ (Q.filter (fun q => fs 1 q.1 < fs 1 q.2.2.2)).card +
        (Q.filter (fun q => fs (-1) q.1 < fs (-1) q.2.2.2)).card := by exact_mod_cast hsplit
    push_neg at hp
    linarith

end OMAProof89957H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R3_H2_R2.H1 := OMAProof89957H1.main
