import OMAReductions.R_Erdos101_erdos_101_R22_H2_R3_H2_R1
import Mathlib
namespace OMAProof93258H1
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

lemma l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset] at h2
  exact h2

lemma l4_det {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L := by
  obtain ⟨⟨p, hp, q, hq, hpq, he⟩, -⟩ := h
  exact ⟨p, hp, q, hq, hpq, he⟩

/-- A fibre bound: points of `S` on a four-point line. -/
lemma fib4 {α : Type*} {S : Finset ℝ²} (s : Finset α) (g : α → ℝ²)
    (L : AffineSubspace ℝ ℝ²)
    (hg : ∀ x ∈ s, g x ∈ S ∧ g x ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hinj : Set.InjOn g s) : s.card ≤ 4 := by
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  · rw [← l4_four (hg x hx).2.2]
    exact Finset.card_le_card_of_injOn g
      (fun y hy => Finset.mem_filter.mpr ⟨(hg y hy).1, (hg y hy).2.1⟩) hinj

lemma line_eq_of_two {L : AffineSubspace ℝ ℝ²} {S : Finset ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨a, -, b, -, -, he⟩ := l4_det hL
  rw [← he]
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [he]; exact hp) (by rw [he]; exact hq) hpq

lemma l4fin (T : Finset ℝ²) : (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  apply Set.Finite.subset ((T ×ˢ T : Finset (ℝ² × ℝ²)).finite_toSet.image
    (fun pq => line[ℝ, pq.1, pq.2]))
  intro L hL
  obtain ⟨p, hp, q, hq, -, he⟩ := l4_det hL
  exact ⟨(p, q), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp, hq⟩), he⟩


theorem main : OMA.R_Erdos101_erdos_101_R22_H2_R3_H2_R1.H1 := by
  intro δ hδ
  refine ⟨(δ / 4) ^ 4 / 3456, by positivity, ⌈48 / δ⌉₊ + 1, ?_⟩
  intro T hM hT5 hdeg
  classical
  have hρ : (0 : ℝ) < δ / 4 := by positivity
  have hn12 : 12 ≤ δ / 4 * (T.card : ℝ) := by
    have h1 : (48 / δ : ℝ) ≤ ⌈48 / δ⌉₊ := Nat.le_ceil _
    have h2 : ((⌈48 / δ⌉₊ + 1 : ℕ) : ℝ) ≤ T.card := by exact_mod_cast hM
    push_cast at h2
    have : 48 / δ ≤ T.card := by linarith
    rw [div_le_iff₀ hδ] at this
    linarith
  -- generic projection
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam ∉ ((T ×ˢ T).filter (fun pq => pq.1 1 ≠ pq.2 1)).image
      (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)) := Infinite.exists_notMem_finset _
  set f : ℝ² →ₗ[ℝ] ℝ := ((EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ) +
    lam • (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ)).toLinearMap with hf
  have hfapp : ∀ p : ℝ², f p = p 0 + lam * p 1 := by
    intro p; rw [hf]; simp
  have hfinj : Set.InjOn f (T : Set ℝ²) := by
    intro p hp q hq h
    rw [hfapp, hfapp] at h
    by_cases h1 : p 1 = q 1
    · have h0 : p 0 = q 0 := by rw [h1] at h; linarith
      ext i; fin_cases i
      · exact h0
      · exact h1
    · exfalso
      apply hlam
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1⟩, ?_⟩
      simp only
      have hd : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
      field_simp
      linarith
  set Lall := (l4fin T).toFinset with hLall
  have hmemL : ∀ L, L ∈ Lall ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²) := fun L =>
    Set.Finite.mem_toFinset _
  -- number of lines
  have hLcard : δ / 4 * (T.card : ℝ) ^ 2 ≤ Lall.card := by
    have hswap : ∑ p ∈ T, (Lall.filter (fun L => p ∈ L)).card =
        ∑ L ∈ Lall, (T.filter (fun p => p ∈ L)).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    have hrhs : ∑ L ∈ Lall, (T.filter (fun p => p ∈ L)).card = Lall.card * 4 := by
      rw [Finset.sum_congr rfl (fun L hL => l4_four ((hmemL L).mp hL)), Finset.sum_const,
        smul_eq_mul]
    have hper : ∀ p ∈ T, δ * (T.card : ℝ) ≤ (Lall.filter (fun L => p ∈ L)).card := by
      intro p hp
      have e : {L ∈ linesWithPointsFor 4 (T : Set ℝ²) | p ∈ L} =
          ((Lall.filter (fun L => p ∈ L) : Finset _) : Set (AffineSubspace ℝ ℝ²)) := by
        ext L; simp only [Set.mem_setOf_eq, Finset.coe_filter, hmemL]
      have := hdeg p hp
      rwa [e, Set.ncard_coe_finset] at this
    have hsum : ∑ p ∈ T, δ * (T.card : ℝ) ≤ ∑ p ∈ T, ((Lall.filter (fun L => p ∈ L)).card : ℝ) :=
      Finset.sum_le_sum hper
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have h2 : ∑ p ∈ T, ((Lall.filter (fun L => p ∈ L)).card : ℝ) = (Lall.card : ℝ) * 4 := by
      have := congrArg (fun m : ℕ => (m : ℝ)) (hswap.trans hrhs)
      push_cast at this; exact this
    rw [h2] at hsum
    nlinarith
  -- sorted projections of each line
  let PL : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => T.filter (fun p => p ∈ L)
  have hPL4 : ∀ L ∈ Lall, ((PL L).image f).card = 4 := by
    intro L hL
    rw [Finset.card_image_of_injOn (fun a ha b hb h => hfinj (Finset.mem_filter.mp ha).1
      (Finset.mem_filter.mp hb).1 h)]
    exact l4_four ((hmemL L).mp hL)
  let xs : Fin 4 → AffineSubspace ℝ ℝ² → ℝ := fun i L =>
    if h : ((PL L).image f).card = 4 then ((PL L).image f).orderEmbOfFin h i else 0
  have hx : ∀ L (hL : L ∈ Lall), ∀ i, xs i L = ((PL L).image f).orderEmbOfFin (hPL4 L hL) i := by
    intro L hL i; simp only [xs, dif_pos (hPL4 L hL)]
  have hxlt : ∀ L ∈ Lall, ∀ i j : Fin 4, i < j → xs i L < xs j L := by
    intro L hL i j hij; rw [hx L hL, hx L hL]
    exact (Finset.orderEmbOfFin _ _).strictMono hij
  let pt : Fin 4 → AffineSubspace ℝ ℝ² → ℝ² := fun i L =>
    if h : ∃ z ∈ PL L, f z = xs i L then h.choose else 0
  have hpt : ∀ L ∈ Lall, ∀ i, pt i L ∈ T ∧ pt i L ∈ L ∧ f (pt i L) = xs i L := by
    intro L hL i
    have hm : xs i L ∈ (PL L).image f := by
      rw [hx L hL i]; exact Finset.orderEmbOfFin_mem _ _ _
    have h : ∃ z ∈ PL L, f z = xs i L := Finset.mem_image.mp hm
    simp only [pt, dif_pos h]
    obtain ⟨h1, h2⟩ := h.choose_spec
    exact ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h1).2, h2⟩
  have hptne : ∀ L ∈ Lall, ∀ i j : Fin 4, i < j → pt i L ≠ pt j L := by
    intro L hL i j hij h
    have := hxlt L hL i j hij
    rw [← (hpt L hL i).2.2, ← (hpt L hL j).2.2, h] at this
    exact lt_irrefl _ this
  have hpair : ∀ i j : Fin 4, i < j →
      Set.InjOn (fun L => (xs i L, xs j L)) (Lall : Set (AffineSubspace ℝ ℝ²)) := by
    intro i j hij L hL L' hL' heq
    have hL1 : L ∈ Lall := hL
    have hL1' : L' ∈ Lall := hL'
    simp only [Prod.mk.injEq] at heq
    have e1 : pt i L = pt i L' := hfinj (hpt L hL1 i).1 (hpt L' hL1' i).1
      (by rw [(hpt L hL1 i).2.2, (hpt L' hL1' i).2.2, heq.1])
    have e2 : pt j L = pt j L' := hfinj (hpt L hL1 j).1 (hpt L' hL1' j).1
      (by rw [(hpt L hL1 j).2.2, (hpt L' hL1' j).2.2, heq.2])
    have l1 := line_eq_of_two ((hmemL L).mp hL1) (hpt L hL1 i).2.1 (hpt L hL1 j).2.1
      (hptne L hL1 i j hij)
    have l2 := line_eq_of_two ((hmemL L').mp hL1') (hpt L' hL1' i).2.1 (hpt L' hL1' j).2.1
      (hptne L' hL1' i j hij)
    rw [← l1, ← l2, e1, e2]
  have hsubV : ∀ L ∈ Lall, ∀ i, xs i L ∈ T.image f := fun L hL i => by
    rw [← (hpt L hL i).2.2]; exact Finset.mem_image_of_mem _ (hpt L hL i).1
  obtain ⟨a, b, c, habc⟩ := sweep (δ / 4) hρ T.card hn12 Lall (T.image f) Finset.card_image_le
    (xs 0) (xs 1) (xs 2) (xs 3)
    (fun L hL => ⟨hsubV L hL 0, hsubV L hL 1, hsubV L hL 2, hsubV L hL 3,
      hxlt L hL 0 1 (by decide), hxlt L hL 1 2 (by decide), hxlt L hL 2 3 (by decide)⟩)
    (hpair 0 1 (by decide)) (hpair 1 2 (by decide)) (hpair 2 3 (by decide)) hLcard
  set D := Lall.filter (fun L => xs 0 L < a ∧ a < xs 1 L ∧ xs 1 L < b ∧ b < xs 2 L ∧
    xs 2 L < c ∧ c < xs 3 L) with hD
  have hTpos : (0 : ℝ) < T.card := by
    by_contra hh; push_neg at hh; nlinarith
  have hDpos : 0 < D.card := by
    have : (0 : ℝ) < D.card := lt_of_lt_of_le (by positivity) habc
    exact_mod_cast this
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hDpos
  have hmS := (Finset.mem_filter.mp hm).2
  have hab : a < b := lt_trans hmS.2.1 hmS.2.2.1
  have hbc : b < c := lt_trans hmS.2.2.2.1 hmS.2.2.2.2.1
  refine ⟨f, a, b, c, hab, hbc, ?_⟩
  set Sset := {L ∈ linesWithPointsFor 4 (T : Set ℝ²) |
          (∃ p ∈ T, p ∈ L ∧ f p < a) ∧
          (∃ p ∈ T, p ∈ L ∧ a ≤ f p ∧ f p < b) ∧
          (∃ p ∈ T, p ∈ L ∧ b ≤ f p ∧ f p < c) ∧
          (∃ p ∈ T, p ∈ L ∧ c ≤ f p)} with hSset
  have hDsub : (D : Set (AffineSubspace ℝ ℝ²)) ⊆ Sset := by
    intro L hL
    obtain ⟨hLL, s0, s1, s2, s3, s4, s5⟩ := Finset.mem_filter.mp hL
    have q0 := hpt L hLL 0
    have q1 := hpt L hLL 1
    have q2 := hpt L hLL 2
    have q3 := hpt L hLL 3
    refine ⟨(hmemL L).mp hLL, ⟨pt 0 L, q0.1, q0.2.1, ?_⟩, ⟨pt 1 L, q1.1, q1.2.1, ?_, ?_⟩,
      ⟨pt 2 L, q2.1, q2.2.1, ?_, ?_⟩, ⟨pt 3 L, q3.1, q3.2.1, ?_⟩⟩
    · rw [q0.2.2]; exact s0
    · rw [q1.2.2]; exact s1.le
    · rw [q1.2.2]; exact s2
    · rw [q2.2.2]; exact s3.le
    · rw [q2.2.2]; exact s4
    · rw [q3.2.2]; exact s5.le
  have hSfin : Sset.Finite := (l4fin T).subset (fun L hL => hL.1)
  have hle : D.card ≤ Sset.ncard := by
    rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hDsub hSfin
  have hle' : (D.card : ℝ) ≤ Sset.ncard := by exact_mod_cast hle
  linarith

end OMAProof93258H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R22_H2_R3_H2_R1.H1 := OMAProof93258H1.main
