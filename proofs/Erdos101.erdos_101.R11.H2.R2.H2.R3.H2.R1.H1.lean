import OMAReductions.R_Erdos101_erdos_101_R11_H2_R2_H2_R3_H2_R1
import Mathlib
namespace OMAProof89883H1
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

theorem main : OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R3_H2_R1.H1 := by
  intro η hη
  refine ⟨η ^ 4 / 3456, by positivity, ⌈12 / η⌉₊ + 1, ?_⟩
  intro Z Q hM hQcard hQ hint
  classical
  -- generic projection
  let bad : Finset ℝ := (Z ×ˢ Z).image (fun zw => -((zw.1.re - zw.2.re) / (zw.1.im - zw.2.im)))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  let p : ℂ → ℝ := fun z => z.re + t * z.im
  have hpinj : Set.InjOn p (Z : Set ℂ) := by
    intro z hz w hw h
    simp only [p] at h
    by_cases him : z.im = w.im
    · apply Complex.ext
      · rw [him] at h; linarith
      · exact him
    · exfalso; apply ht
      refine Finset.mem_image.mpr ⟨(z, w), Finset.mem_product.mpr ⟨hz, hw⟩, ?_⟩
      have hne : z.im - w.im ≠ 0 := sub_ne_zero.mpr him
      field_simp
      linarith
  have hAcard : ∀ F ∈ Q, (F.image p).card = 4 := by
    intro F hF
    rw [Finset.card_image_of_injOn (fun a ha b hb h => hpinj ((hQ F hF).1 ha) ((hQ F hF).1 hb) h)]
    exact (hQ F hF).2
  let xs : Fin 4 → Finset ℂ → ℝ := fun i F =>
    if hl : (F.image p).card = 4 then (F.image p).orderEmbOfFin hl i else 0
  have hx : ∀ F (hF : F ∈ Q), ∀ i, xs i F = (F.image p).orderEmbOfFin (hAcard F hF) i := by
    intro F hF i
    simp only [xs, dif_pos (hAcard F hF)]
  have hxmem : ∀ F ∈ Q, ∀ i, xs i F ∈ F.image p := by
    intro F hF i; rw [hx F hF i]; exact Finset.orderEmbOfFin_mem _ _ _
  have hxlt : ∀ F ∈ Q, ∀ i j : Fin 4, i < j → xs i F < xs j F := by
    intro F hF i j hij; rw [hx F hF, hx F hF]
    exact (Finset.orderEmbOfFin _ _).strictMono hij
  let pt : Fin 4 → Finset ℂ → ℂ := fun i F =>
    if h : ∃ z ∈ F, p z = xs i F then h.choose else 0
  have hpt : ∀ F ∈ Q, ∀ i, pt i F ∈ F ∧ p (pt i F) = xs i F := by
    intro F hF i
    have h : ∃ z ∈ F, p z = xs i F := Finset.mem_image.mp (hxmem F hF i)
    simp only [pt, dif_pos h]
    exact h.choose_spec
  have hpair : ∀ i j : Fin 4, i < j →
      Set.InjOn (fun F => (xs i F, xs j F)) (Q : Set (Finset ℂ)) := by
    intro i j hij F hF F' hF' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hu, hu'⟩ := hpt F hF i
    obtain ⟨hv, hv'⟩ := hpt F hF j
    obtain ⟨hu2, hu2'⟩ := hpt F' hF' i
    obtain ⟨hv2, hv2'⟩ := hpt F' hF' j
    have e1 : pt i F = pt i F' := hpinj ((hQ F hF).1 hu) ((hQ F' hF').1 hu2)
      (by rw [hu', hu2', heq.1])
    have e2 : pt j F = pt j F' := hpinj ((hQ F hF).1 hv) ((hQ F' hF').1 hv2)
      (by rw [hv', hv2', heq.2])
    have huv : pt i F ≠ pt j F := by
      intro h'
      have := hxlt F hF i j hij
      rw [← hu', ← hv', h'] at this
      exact lt_irrefl _ this
    apply hint F hF F' hF'
    have hsub : ({pt i F, pt j F} : Finset ℂ) ⊆ F ∩ F' := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hu, e1 ▸ hu2⟩
      · exact Finset.mem_inter.mpr ⟨hv, e2 ▸ hv2⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair huv] at this
  have hn12 : 12 ≤ η * (Z.card : ℝ) := by
    have h1 : (12 / η : ℝ) ≤ ⌈12 / η⌉₊ := Nat.le_ceil _
    have h2 : ((⌈12 / η⌉₊ + 1 : ℕ) : ℝ) ≤ Z.card := by exact_mod_cast hM
    push_cast at h2
    have : 12 / η ≤ Z.card := by linarith
    rwa [div_le_iff₀ hη, mul_comm] at this
  have hsubV : ∀ F ∈ Q, ∀ i, xs i F ∈ Z.image p := fun F hF i =>
    Finset.image_subset_image (hQ F hF).1 (hxmem F hF i)
  obtain ⟨a, b, c, habc⟩ := sweep η hη Z.card hn12 Q (Z.image p) Finset.card_image_le
    (xs 0) (xs 1) (xs 2) (xs 3)
    (fun F hF => ⟨hsubV F hF 0, hsubV F hF 1, hsubV F hF 2, hsubV F hF 3,
      hxlt F hF 0 1 (by decide), hxlt F hF 1 2 (by decide), hxlt F hF 2 3 (by decide)⟩)
    (hpair 0 1 (by decide)) (hpair 1 2 (by decide)) (hpair 2 3 (by decide)) hQcard
  set D := Q.filter (fun F => xs 0 F < a ∧ a < xs 1 F ∧ xs 1 F < b ∧ b < xs 2 F ∧
    xs 2 F < c ∧ c < xs 3 F) with hD
  have hinjE : Set.InjOn (fun F => (pt 0 F, pt 3 F)) (D : Set (Finset ℂ)) := by
    intro F hF F' hF' heq
    have hFQ := (Finset.mem_filter.mp hF).1
    have hF'Q := (Finset.mem_filter.mp hF').1
    simp only [Prod.mk.injEq] at heq
    apply hpair 0 3 (by decide) hFQ hF'Q
    simp only [Prod.mk.injEq]
    exact ⟨by rw [← (hpt F hFQ 0).2, ← (hpt F' hF'Q 0).2, heq.1],
      by rw [← (hpt F hFQ 3).2, ← (hpt F' hF'Q 3).2, heq.2]⟩
  refine ⟨t, a, b, c, D.image (fun F => (pt 0 F, pt 3 F)), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinjE]; exact habc
  · intro e he
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hFQ, s0, s1, s2, s3, s4, s5⟩ := Finset.mem_filter.mp hF
    refine ⟨F, hFQ, pt 1 F, (hpt F hFQ 1).1, pt 2 F, (hpt F hFQ 2).1,
      (hpt F hFQ 0).1, (hpt F hFQ 3).1, ?_⟩
    show p (pt 0 F) < a ∧ a < p (pt 1 F) ∧ p (pt 1 F) < b ∧ b < p (pt 2 F) ∧
      p (pt 2 F) < c ∧ c < p (pt 3 F)
    rw [(hpt F hFQ 0).2, (hpt F hFQ 1).2, (hpt F hFQ 2).2, (hpt F hFQ 3).2]
    exact ⟨s0, s1, s2, s3, s4, s5⟩

end OMAProof89883H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R3_H2_R1.H1 := OMAProof89883H1.main
