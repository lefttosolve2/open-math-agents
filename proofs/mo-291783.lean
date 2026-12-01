import OMAStatements.S_mo_291783

/-!
Counterexample to the clopen-base property for limiting layers in a connected metric space:
we build a comb-like subspace of ℝ × ℝ from a horizontal ray, a vertical segment, and
infinitely many inverted-L teeth accumulating on the bottom of the vertical segment,
with U removing the teeth bases and keeping the upper portion of the vertical segment.
-/

namespace OMA.S_mo_291783_proof

open OMA.S_mo_291783

noncomputable def h (n : ℕ) : ℝ := 1 - ((n : ℝ) + 2)⁻¹

lemma h_ge_half (n : ℕ) : (1 / 2 : ℝ) ≤ h n := by
  unfold h
  have h1 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : ((n : ℝ) + 2)⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h1
  linarith

lemma h_lt_one (n : ℕ) : h n < 1 := by
  unfold h
  have h1 : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
  linarith

lemma h_strictMono : StrictMono h := by
  intro a b hab
  unfold h
  have h1 : (a : ℝ) + 2 < (b : ℝ) + 2 := by
    have : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
    linarith
  have h2 : ((b : ℝ) + 2)⁻¹ < ((a : ℝ) + 2)⁻¹ :=
    inv_strictAnti₀ (by positivity) h1
  linarith

lemma h_mono : Monotone h := h_strictMono.monotone

def B : Set (ℝ × ℝ) := {p | 1 ≤ p.1 ∧ p.2 = 0}

def PC : Set (ℝ × ℝ) := {p | p.1 = 0 ∧ 1 ≤ p.2 ∧ p.2 ≤ 3}

def L (n : ℕ) : Set (ℝ × ℝ) :=
  {p | (p.1 = (n : ℝ) + 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ h n) ∨
       (0 ≤ p.1 ∧ p.1 ≤ (n : ℝ) + 1 ∧ p.2 = h n)}

def XSet : Set (ℝ × ℝ) := B ∪ PC ∪ ⋃ n : ℕ, L n

lemma isClosed_L (n : ℕ) : IsClosed (L n) := by
  have h1 : IsClosed {p : ℝ × ℝ | p.1 = (n : ℝ) + 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ h n} := by
    refine IsClosed.inter (isClosed_eq continuous_fst continuous_const) ?_
    exact IsClosed.inter (isClosed_le continuous_const continuous_snd)
      (isClosed_le continuous_snd continuous_const)
  have h2 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ (n : ℝ) + 1 ∧ p.2 = h n} := by
    refine IsClosed.inter (isClosed_le continuous_const continuous_fst) ?_
    exact IsClosed.inter (isClosed_le continuous_fst continuous_const)
      (isClosed_eq continuous_snd continuous_const)
  exact h1.union h2

lemma isPreconnected_B : IsPreconnected B := by
  have hB : B = (fun x : ℝ => (x, (0 : ℝ))) '' Set.Ici 1 := by
    ext p
    simp only [B, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ici]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, Prod.ext rfl h2.symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨hx, rfl⟩
  rw [hB]
  exact isPreconnected_Ici.image _ (continuous_id.prodMk continuous_const).continuousOn

lemma isPreconnected_PC : IsPreconnected PC := by
  have hPC : PC = (fun y : ℝ => ((0 : ℝ), y)) '' Set.Icc 1 3 := by
    ext p
    simp only [PC, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨p.2, ⟨h2, h3⟩, Prod.ext h1.symm rfl⟩
    · rintro ⟨y, ⟨h2, h3⟩, rfl⟩; exact ⟨rfl, h2, h3⟩
  rw [hPC]
  exact isPreconnected_Icc.image _ (continuous_const.prodMk continuous_id).continuousOn

lemma isPreconnected_L (n : ℕ) : IsPreconnected (L n) := by
  let V : Set (ℝ × ℝ) := {p | p.1 = (n : ℝ) + 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ h n}
  let H : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ (n : ℝ) + 1 ∧ p.2 = h n}
  have hV : IsPreconnected V := by
    have : V = (fun y : ℝ => ((n : ℝ) + 1, y)) '' Set.Icc 0 (h n) := by
      ext p; simp only [V, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨p.2, ⟨h2, h3⟩, Prod.ext h1.symm rfl⟩
      · rintro ⟨y, ⟨h2, h3⟩, rfl⟩; exact ⟨rfl, h2, h3⟩
    rw [this]
    exact isPreconnected_Icc.image _ (continuous_const.prodMk continuous_id).continuousOn
  have hH : IsPreconnected H := by
    have : H = (fun x : ℝ => (x, h n)) '' Set.Icc 0 ((n : ℝ) + 1) := by
      ext p; simp only [H, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨p.1, ⟨h1, h2⟩, Prod.ext rfl h3.symm⟩
      · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2, rfl⟩
    rw [this]
    exact isPreconnected_Icc.image _ (continuous_id.prodMk continuous_const).continuousOn
  have hVH : (V ∩ H).Nonempty := by
    refine ⟨((n : ℝ) + 1, h n), ?_, ?_⟩
    · exact ⟨rfl, by linarith [h_ge_half n], le_rfl⟩
    · exact ⟨by positivity, le_rfl, rfl⟩
  exact hV.union' hVH hH

lemma isConnected_XSet : IsConnected XSet := by
  let M : Set (ℝ × ℝ) := B ∪ ⋃ n : ℕ, L n
  have hM_pre : IsPreconnected M := by
    intro u v hu hv hM hMu hMv
    rcases hMu with ⟨p, hpM, hpu⟩
    rcases hMv with ⟨q, hqM, hqv⟩
    have hB_meet : ∀ n : ℕ, ((B ∪ L n) ∩ (u ∩ v)).Nonempty → (M ∩ (u ∩ v)).Nonempty := by
      rintro n ⟨r, hr, hruv⟩
      refine ⟨r, ?_, hruv⟩
      rcases hr with hB | hL
      · exact Or.inl hB
      · exact Or.inr (Set.mem_iUnion.mpr ⟨n, hL⟩)
    have hBL : ∀ n : ℕ, IsPreconnected (B ∪ L n) := by
      intro n
      refine isPreconnected_B.union' ?_ (isPreconnected_L n)
      exact ⟨((n : ℝ) + 1, 0), ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], rfl⟩,
        Or.inl ⟨rfl, le_rfl, by linarith [h_ge_half n]⟩⟩
    have hB_nonempty : B.Nonempty := ⟨((1 : ℝ), (0 : ℝ)), ⟨le_rfl, rfl⟩⟩
    have hp_or_q : ∀ r ∈ M, (r ∈ B ∨ ∃ n, r ∈ L n) := fun r hr => by
      rcases hr with hB | hL
      · exact Or.inl hB
      · exact Or.inr (Set.mem_iUnion.mp hL)
    have hB_uv : (B ∩ u).Nonempty ∨ (B ∩ v).Nonempty := by
      rcases hB_nonempty with ⟨b, hb⟩
      rcases hM (Or.inl hb) with hbu | hbv
      · exact Or.inl ⟨b, hb, hbu⟩
      · exact Or.inr ⟨b, hb, hbv⟩
    rcases hB_uv with ⟨b, hb, hbu⟩ | ⟨b, hb, hbv⟩
    · rcases hqM with hqB | hqL
      · obtain ⟨r, hrB, hruv⟩ := isPreconnected_B u v hu hv
          (Set.Subset.trans Set.subset_union_left hM) ⟨b, hb, hbu⟩ ⟨q, hqB, hqv⟩
        exact ⟨r, Or.inl hrB, hruv⟩
      · obtain ⟨n, hqn⟩ := Set.mem_iUnion.mp hqL
        have hsub : B ∪ L n ⊆ u ∪ v := by
          refine Set.Subset.trans ?_ hM
          rintro r (hrB | hrL)
          · exact Or.inl hrB
          · exact Or.inr (Set.mem_iUnion.mpr ⟨n, hrL⟩)
        exact hB_meet n ((hBL n) u v hu hv hsub ⟨b, Or.inl hb, hbu⟩ ⟨q, Or.inr hqn, hqv⟩)
    · rcases hpM with hpB | hpL
      · obtain ⟨r, hrB, hruv⟩ := isPreconnected_B u v hu hv
          (Set.Subset.trans Set.subset_union_left hM) ⟨p, hpB, hpu⟩ ⟨b, hb, hbv⟩
        exact ⟨r, Or.inl hrB, hruv⟩
      · obtain ⟨n, hpn⟩ := Set.mem_iUnion.mp hpL
        have hsub : B ∪ L n ⊆ u ∪ v := by
          refine Set.Subset.trans ?_ hM
          rintro r (hrB | hrL)
          · exact Or.inl hrB
          · exact Or.inr (Set.mem_iUnion.mpr ⟨n, hrL⟩)
        exact hB_meet n ((hBL n) u v hu hv hsub ⟨p, Or.inr hpn, hpu⟩ ⟨b, Or.inl hb, hbv⟩)
  have h01_cl : ((0 : ℝ), (1 : ℝ)) ∈ closure M := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨((0 : ℝ), h n), Or.inr (Set.mem_iUnion.mpr ⟨n, Or.inr ⟨le_rfl, by positivity, rfl⟩⟩), ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa using hε, ?_⟩
    have hdiff : dist (1 : ℝ) (h n) = ((n : ℝ) + 2)⁻¹ := by
      rw [Real.dist_eq, h]
      have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      simp [abs_of_pos hpos]
    rw [hdiff]
    have hle : ((n : ℝ) + 2)⁻¹ < 1 / ((n : ℝ) + 1) := by
      rw [one_div]
      exact inv_strictAnti₀ (by positivity) (by linarith)
    exact hle.trans hn
  have hM1_pre : IsPreconnected (M ∪ {((0 : ℝ), (1 : ℝ))}) := by
    have hsub : M ⊆ M ∪ {((0 : ℝ), (1 : ℝ))} := Set.subset_union_left
    have hsub2 : M ∪ {((0 : ℝ), (1 : ℝ))} ⊆ closure M := by
      rintro p (hp | rfl)
      · exact subset_closure hp
      · exact h01_cl
    exact hM_pre.subset_closure hsub hsub2
  have hmeet : ((M ∪ {((0 : ℝ), (1 : ℝ))}) ∩ PC).Nonempty :=
    ⟨((0 : ℝ), (1 : ℝ)), Or.inr rfl, ⟨rfl, le_rfl, by norm_num⟩⟩
  have hXeq : XSet = (M ∪ {((0 : ℝ), (1 : ℝ))}) ∪ PC := by
    ext p
    simp only [XSet, M, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ((hB | hPC) | hL)
      · exact Or.inl (Or.inl (Or.inl hB))
      · exact Or.inr hPC
      · exact Or.inl (Or.inl (Or.inr hL))
    · rintro ((hM | rfl) | hPC)
      · rcases hM with hB | hL
        · exact Or.inl (Or.inl hB)
        · exact Or.inr hL
      · exact Or.inl (Or.inr ⟨rfl, le_rfl, by norm_num⟩)
      · exact Or.inl (Or.inr hPC)
  rw [hXeq]
  refine ⟨⟨((1 : ℝ), (0 : ℝ)), Or.inl (Or.inl (Or.inl ⟨le_rfl, rfl⟩))⟩, hM1_pre.union' hmeet isPreconnected_PC⟩

abbrev XSpace := {p : ℝ × ℝ // p ∈ XSet}

instance : ConnectedSpace XSpace := by
  let x0 : XSpace := ⟨((1 : ℝ), (0 : ℝ)), Or.inl (Or.inl ⟨le_rfl, rfl⟩)⟩
  refine { toPreconnectedSpace := ⟨?_⟩, toNonempty := ⟨x0⟩ }
  exact (Topology.IsInducing.subtypeVal).isPreconnected_image.mp
    (by simpa using isConnected_XSet.isPreconnected)

def U : Set XSpace :=
  {p | (p.val.2 = 0 ∧ ∀ n : ℕ, p.val.1 ≠ (n : ℝ) + 1) ∨ 2 < p.val.2}

lemma isOpen_U : IsOpen U := by
  rw [Metric.isOpen_iff]
  intro p hp
  rcases hp with ⟨hp2, hpn⟩ | hp2
  · have hpB : p.val ∈ B := by
      rcases p.2 with (hB | hPC) | hL
      · exact hB
      · exfalso; linarith [hPC.2.1]
      · exfalso
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hL
        rcases hn with ⟨h1, _⟩ | ⟨_, _, h3⟩
        · exact hpn n h1
        · linarith [h_ge_half n]
    have hp1_ge : 1 ≤ p.val.1 := hpB.1
    let m : ℕ := Nat.floor p.val.1
    have hm_le : (m : ℝ) ≤ p.val.1 := Nat.floor_le (by linarith)
    have hp_lt_succ : p.val.1 < (m : ℝ) + 1 := Nat.lt_floor_add_one p.val.1
    have hm_ge1 : 1 ≤ m := Nat.le_floor (by simpa using hp1_ge)
    have hm_lt : (m : ℝ) < p.val.1 := by
      rcases eq_or_lt_of_le hm_le with h_eq | h_lt
      · exfalso
        have : p.val.1 = ((m - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub hm_ge1, Nat.cast_one]
          linarith
        exact hpn (m - 1) this
      · exact h_lt
    let δ : ℝ := min (1 / 4) (min (p.val.1 - m) ((m : ℝ) + 1 - p.val.1))
    have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
    refine ⟨δ, hδ, fun q hq => ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, max_lt_iff] at hq
    have hqx : (m : ℝ) < q.val.1 ∧ q.val.1 < (m : ℝ) + 1 := by
      have h1 : |q.val.1 - p.val.1| < δ := hq.1
      have h2 : δ ≤ p.val.1 - m := (min_le_right _ _).trans (min_le_left _ _)
      have h3 : δ ≤ (m : ℝ) + 1 - p.val.1 := (min_le_right _ _).trans (min_le_right _ _)
      rw [abs_lt] at h1
      constructor <;> linarith
    have hqy : q.val.2 < 1 / 4 := by
      have h1 : |q.val.2 - p.val.2| < δ := hq.2
      rw [hp2, sub_zero, abs_lt] at h1
      have h2 : δ ≤ 1 / 4 := min_le_left _ _
      linarith
    have hqn : ∀ n : ℕ, q.val.1 ≠ (n : ℝ) + 1 := by
      intro n hn
      have hn1 : (m : ℝ) < (n : ℝ) + 1 := hn ▸ hqx.1
      have hn2 : (n : ℝ) + 1 < (m : ℝ) + 1 := hn ▸ hqx.2
      have hlt1 : m < n + 1 := by exact_mod_cast hn1
      have hlt2 : n < m := by exact_mod_cast (by linarith : (n : ℝ) < (m : ℝ))
      omega
    have hqy0 : q.val.2 = 0 := by
      rcases q.2 with (hB | hPC) | hL
      · exact hB.2
      · exfalso; linarith [hPC.2.1]
      · exfalso
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hL
        rcases hn with ⟨h1, _⟩ | ⟨_, _, h3⟩
        · exact hqn n h1
        · linarith [h_ge_half n]
    exact Or.inl ⟨hqy0, hqn⟩
  · refine ⟨p.val.2 - 2, by linarith, fun q hq => ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, max_lt_iff] at hq
    have h1 : |q.val.2 - p.val.2| < p.val.2 - 2 := hq.2
    rw [abs_lt] at h1
    exact Or.inr (by linarith)

lemma mem_closure_U_iff (p : XSpace) : p ∈ closure U ↔ p.val.2 = 0 ∨ 2 ≤ p.val.2 := by
  constructor
  · intro hp
    have hclosed : IsClosed {q : XSpace | q.val.2 = 0 ∨ 2 ≤ q.val.2} := by
      have hc : Continuous (fun q : XSpace => q.val.2) := continuous_snd.comp continuous_subtype_val
      exact (isClosed_eq hc continuous_const).union (isClosed_le continuous_const hc)
    have hsub : U ⊆ {q : XSpace | q.val.2 = 0 ∨ 2 ≤ q.val.2} := by
      rintro q (⟨hq, _⟩ | hq)
      · exact Or.inl hq
      · exact Or.inr hq.le
    exact (hclosed.closure_subset_iff.mpr hsub) hp
  · intro hp
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases hp with hp0 | hp2
    · by_cases hpu : p ∈ U
      · exact ⟨p, hpu, by simp [hε]⟩
      · have hpB : p.val ∈ B := by
          rcases p.2 with (hB | hPC) | hL
          · exact hB
          · exfalso; linarith [hPC.2.1]
          · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hL
            rcases hn with ⟨h1, _⟩ | ⟨_, _, h3⟩
            · exact ⟨by rw [h1]; linarith [Nat.cast_nonneg (α := ℝ) n], hp0⟩
            · exfalso; linarith [h_ge_half n]
        have hnot : ¬ (∀ n : ℕ, p.val.1 ≠ (n : ℝ) + 1) := fun hall => hpu (Or.inl ⟨hp0, hall⟩)
        push Not at hnot
        obtain ⟨n, hn⟩ := hnot
        let δ : ℝ := min (1 / 2) (ε / 2)
        have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
        have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
        have hδ_lt : δ < ε := (min_le_right _ _).trans_lt (by linarith)
        let qv : ℝ × ℝ := (p.val.1 + δ, 0)
        have hqX : qv ∈ XSet := Or.inl (Or.inl ⟨by linarith [hpB.1], rfl⟩)
        let q : XSpace := ⟨qv, hqX⟩
        refine ⟨q, Or.inl ⟨rfl, ?_⟩, ?_⟩
        · intro m hm
          have h1 : (m : ℝ) + 1 = (n : ℝ) + 1 + δ := by linarith [hn]
          have hlt1 : (n : ℝ) < (m : ℝ) := by linarith
          have hlt2 : (m : ℝ) < (n : ℝ) + 1 := by linarith
          have hmn1 : n < m := by exact_mod_cast hlt1
          have hmn2 : m < n + 1 := by exact_mod_cast hlt2
          omega
        · rw [Subtype.dist_eq, Prod.dist_eq, max_lt_iff]
          refine ⟨?_, ?_⟩
          · rw [Real.dist_eq]
            have : p.val.1 - (p.val.1 + δ) = -δ := by ring
            rw [this, abs_neg, abs_of_pos hδ_pos]
            exact hδ_lt
          · rw [Real.dist_eq, hp0, sub_zero, abs_zero]
            exact hε
    · by_cases hpu : p ∈ U
      · exact ⟨p, hpu, by simp [hε]⟩
      · have hp2_eq : p.val.2 = 2 := by
          rcases lt_or_eq_of_le hp2 with hlt | heq
          · exact False.elim (hpu (Or.inr hlt))
          · exact heq.symm
        have hpPC : p.val ∈ PC := by
          rcases p.2 with (hB | hPC) | hL
          · exfalso; linarith [hB.2]
          · exact hPC
          · exfalso
            obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hL
            rcases hn with ⟨_, _, h3⟩ | ⟨_, _, h3⟩
            · linarith [h_lt_one n]
            · linarith [h_lt_one n]
        let δ : ℝ := min (1 / 2) (ε / 2)
        have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
        have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
        have hδ_lt : δ < ε := (min_le_right _ _).trans_lt (by linarith)
        let qv : ℝ × ℝ := (0, 2 + δ)
        have hqX : qv ∈ XSet := Or.inl (Or.inr ⟨rfl, by linarith, by linarith⟩)
        let q : XSpace := ⟨qv, hqX⟩
        refine ⟨q, Or.inr (by change 2 < 2 + δ; linarith), ?_⟩
        rw [Subtype.dist_eq, Prod.dist_eq, max_lt_iff]
        refine ⟨?_, ?_⟩
        · rw [Real.dist_eq, hpPC.1, sub_zero, abs_zero]; exact hε
        · rw [Real.dist_eq, hp2_eq]
          have : (2 : ℝ) - (2 + δ) = -δ := by ring
          rw [this, abs_neg, abs_of_pos hδ_pos]
          exact hδ_lt

lemma L_sep_gt {n m : ℕ} (hnm : n < m) {p q : ℝ × ℝ} (hp : p ∈ L n) (hq : q ∈ L m) :
    min 1 (h (n + 1) - h n) ≤ dist p q := by
  have hp1 : p.1 ≤ (n : ℝ) + 1 := by
    rcases hp with ⟨h1, _⟩ | ⟨_, h2, _⟩
    · exact h1.le
    · exact h2
  have hp2 : p.2 ≤ h n := by
    rcases hp with ⟨_, _, h3⟩ | ⟨_, _, h3⟩
    · exact h3
    · exact h3.le
  rw [Prod.dist_eq]
  rcases hq with ⟨hq1, _, _⟩ | ⟨_, _, hq3⟩
  · have h1 : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by
      have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hnm
      linarith
    have hd : (1 : ℝ) ≤ dist p.1 q.1 := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    exact (min_le_left _ _).trans (hd.trans (le_max_left _ _))
  · have hle : h (n + 1) ≤ h m := h_mono hnm
    have hlt : h n < h (n + 1) := h_strictMono (Nat.lt_succ_self n)
    have hd : h (n + 1) - h n ≤ dist p.2 q.2 := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    exact (min_le_right _ _).trans (hd.trans (le_max_right _ _))

lemma L_sep_ne {n m : ℕ} (hnm : n ≠ m) {p q : ℝ × ℝ} (hp : p ∈ L n) (hq : q ∈ L m) :
    min (min 1 (h (n + 1) - h n)) (if _hn : n = 0 then 1 else min 1 (h n - h (n - 1))) ≤ dist p q := by
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · exact (min_le_left _ _).trans (L_sep_gt hlt hp hq)
  · have hn0 : n ≠ 0 := by omega
    rw [dif_neg hn0]
    have hm_le : m ≤ n - 1 := by omega
    have hq1 : q.1 ≤ (n : ℝ) := by
      have : q.1 ≤ (m : ℝ) + 1 := by
        rcases hq with ⟨h1, _⟩ | ⟨_, h2, _⟩
        · exact h1.le
        · exact h2
      have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n)
      linarith
    have hq2 : q.2 ≤ h (n - 1) := by
      have : q.2 ≤ h m := by
        rcases hq with ⟨_, _, h3⟩ | ⟨_, _, h3⟩
        · exact h3
        · exact h3.le
      exact this.trans (h_mono hm_le)
    have hlt_h : h (n - 1) < h n := h_strictMono (by omega)
    have hdist : min 1 (h n - h (n - 1)) ≤ dist q p := by
      rw [Prod.dist_eq]
      rcases hp with ⟨hp1, _, _⟩ | ⟨_, _, hp3⟩
      · have hd : (1 : ℝ) ≤ dist q.1 p.1 := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        exact (min_le_left _ _).trans (hd.trans (le_max_left _ _))
      · have hd : h n - h (n - 1) ≤ dist q.2 p.2 := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        exact (min_le_right _ _).trans (hd.trans (le_max_right _ _))
    rw [dist_comm] at hdist
    exact (min_le_right _ _).trans hdist

lemma recip_sep (k : ℕ) :
    ∀ r : ℝ, (r = 0 ∨ ∃ j : ℕ, r = ((j : ℝ) + 1)⁻¹) →
      |r - ((k : ℝ) + 1)⁻¹| < (((k : ℝ) + 1) * ((k : ℝ) + 2) * 2)⁻¹ →
      r = ((k : ℝ) + 1)⁻¹ := by
  intro r hr hlt
  have hpos : (0 : ℝ) < ((k : ℝ) + 1) * ((k : ℝ) + 2) * 2 := by positivity
  rcases hr with rfl | ⟨j, rfl⟩
  · exfalso
    rw [zero_sub, abs_neg, abs_of_pos (by positivity)] at hlt
    have hle : (((k : ℝ) + 1) * ((k : ℝ) + 2) * 2)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ := by
      apply inv_anti₀ (by positivity)
      have h1 : (2 : ℝ) ≤ ((k : ℝ) + 2) * 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    linarith
  · by_cases hjk : j = k
    · subst hjk; rfl
    · exfalso
      rcases lt_or_gt_of_ne hjk with hlt_jk | hgt_jk
      · have hj_le : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt_jk
        have hpos_j : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hpos_k : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hinv : ((k : ℝ) + 1)⁻¹ < ((j : ℝ) + 1)⁻¹ := inv_strictAnti₀ hpos_j (by linarith)
        have hdiff : ((j : ℝ) + 1)⁻¹ - ((k : ℝ) + 1)⁻¹ =
            (((k : ℝ) + 1) - ((j : ℝ) + 1)) / (((j : ℝ) + 1) * ((k : ℝ) + 1)) := by
          field_simp
        rw [abs_of_pos (by linarith), hdiff] at hlt
        have hnum : (1 : ℝ) ≤ ((k : ℝ) + 1) - ((j : ℝ) + 1) := by linarith
        have hden : ((j : ℝ) + 1) * ((k : ℝ) + 1) < ((k : ℝ) + 1) * ((k : ℝ) + 2) * 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]
        have h1 : (((k : ℝ) + 1) * ((k : ℝ) + 2) * 2)⁻¹ <
            (((j : ℝ) + 1) * ((k : ℝ) + 1))⁻¹ := inv_strictAnti₀ (by positivity) hden
        have h2 : (((j : ℝ) + 1) * ((k : ℝ) + 1))⁻¹ ≤
            (((k : ℝ) + 1) - ((j : ℝ) + 1)) / (((j : ℝ) + 1) * ((k : ℝ) + 1)) := by
          rw [inv_eq_one_div]
          exact div_le_div_of_nonneg_right hnum (by positivity)
        linarith
      · have hk_le : (k : ℝ) + 2 ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : k + 2 ≤ j + 1)
        have hpos_k : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hpos_j : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hinv : ((j : ℝ) + 1)⁻¹ < ((k : ℝ) + 1)⁻¹ := inv_strictAnti₀ hpos_k (by linarith)
        have hj_inv : ((j : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + 2)⁻¹ := inv_anti₀ (by positivity) hk_le
        have hdiff2 : (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ = ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ := by
          field_simp
          ring
        have hdiff3 : (((k : ℝ) + 1) * ((k : ℝ) + 2) * 2)⁻¹ <
            (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ :=
          inv_strictAnti₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
        rw [abs_sub_comm, abs_of_pos (by linarith)] at hlt
        linarith

def A_set : Set (layers U) :=
  {z | (z.val.1 = 0 ∧ z.val.2.val.2 = 0) ∨
       (∃ k : ℕ, z.val.1 = ((k : ℝ) + 1)⁻¹ ∧ ∃ n ≤ k, z.val.2.val ∈ L n)}

lemma isOpen_A : IsOpen A_set := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  rcases hz with ⟨hz1, hz2⟩ | ⟨k, hzk, n, hnk, hzn⟩
  · let K : ℕ := Nat.floor z.val.2.val.1 + 1
    have hK : z.val.2.val.1 + 1 / 2 < (K : ℝ) + 1 := by
      have h1 : z.val.2.val.1 < (Nat.floor z.val.2.val.1 : ℝ) + 1 :=
        Nat.lt_floor_add_one z.val.2.val.1
      have h2 : (K : ℝ) = (Nat.floor z.val.2.val.1 : ℝ) + 1 := by
        simp [K]
      linarith
    let W : Set (layers U) :=
      {w | w.val.1 < ((K : ℝ) + 1)⁻¹ ∧ |w.val.2.val.1 - z.val.2.val.1| < 1 / 2 ∧
           w.val.2.val.2 < 1 / 4}
    refine ⟨W, ?_, ?_, ?_⟩
    · rintro w ⟨hw1, hw2, hw3⟩
      rcases w.2 with ⟨hw_r0, hw_cl⟩ | ⟨⟨m, hw_rm⟩, hw_nU⟩
      · refine Or.inl ⟨hw_r0, ?_⟩
        rw [mem_closure_U_iff] at hw_cl
        rcases hw_cl with h0 | h2
        · exact h0
        · exfalso; linarith
      · refine Or.inr ⟨m, hw_rm, ?_⟩
        have hmK : K < m := by
          rw [hw_rm] at hw1
          have hinv : (K : ℝ) + 1 < (m : ℝ) + 1 :=
            (inv_lt_inv₀ (by positivity) (by positivity)).mp hw1
          exact_mod_cast (by linarith : (K : ℝ) < (m : ℝ))
        have hw_not_PC : w.val.2.val ∉ PC := fun hPC => by linarith [hPC.2.1]
        have hw_B_or_L : w.val.2.val ∈ B ∨ ∃ j : ℕ, w.val.2.val ∈ L j := by
          rcases w.val.2.2 with (hB | hPC) | hL
          · exact Or.inl hB
          · exact False.elim (hw_not_PC hPC)
          · exact Or.inr (Set.mem_iUnion.mp hL)
        have h_exists_j : ∃ j : ℕ, w.val.2.val ∈ L j ∧ w.val.2.val.1 = (j : ℝ) + 1 := by
          rcases hw_B_or_L with hB | ⟨j, hj⟩
          · have hnot : ¬ (∀ j : ℕ, w.val.2.val.1 ≠ (j : ℝ) + 1) := by
              intro hall
              exact hw_nU (Or.inl ⟨hB.2, hall⟩)
            push Not at hnot
            obtain ⟨j, hj⟩ := hnot
            exact ⟨j, Or.inl ⟨hj, hB.2.symm.le, by linarith [hB.2, h_ge_half j]⟩, hj⟩
          · rcases hj with ⟨hj1, hj2, hj3⟩ | ⟨_, _, hj3⟩
            · exact ⟨j, Or.inl ⟨hj1, hj2, hj3⟩, hj1⟩
            · exfalso; linarith [h_ge_half j]
        obtain ⟨j, hjL, hjx⟩ := h_exists_j
        have hj_lt : j < K := by
          rw [abs_lt] at hw2
          have h1 : (j : ℝ) + 1 < z.val.2.val.1 + 1 / 2 := by linarith
          have h2 : (j : ℝ) + 1 < (K : ℝ) + 1 := h1.trans hK
          exact_mod_cast (by linarith : (j : ℝ) < (K : ℝ))
        exact ⟨j, by omega, hjL⟩
    · have hc1 : Continuous (fun w : layers U => w.val.1) :=
        continuous_fst.comp continuous_subtype_val
      have hc2x : Continuous (fun w : layers U => w.val.2.val.1) :=
        continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
      have hc2y : Continuous (fun w : layers U => w.val.2.val.2) :=
        continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
      refine IsOpen.inter (isOpen_lt hc1 continuous_const) ?_
      refine IsOpen.inter ?_ (isOpen_lt hc2y continuous_const)
      exact isOpen_lt ((continuous_sub_right z.val.2.val.1).comp hc2x |>.abs) continuous_const
    · refine ⟨?_, ?_, ?_⟩
      · rw [hz1]; positivity
      · simp
      · rw [hz2]; norm_num
  · let ε_r : ℝ := (((k : ℝ) + 1) * ((k : ℝ) + 2) * 2)⁻¹
    let δ : ℝ := min (1 / 4) (min (1 - h n) (min (h (n + 1) - h n)
      (if hn0 : n = 0 then (1 / 4 : ℝ) else h n - h (n - 1)))) / 2
    have hε_r : 0 < ε_r := by positivity
    have hδ_pos : 0 < δ := by
      have h1 : 0 < 1 - h n := by linarith [h_lt_one n]
      have h2 : 0 < h (n + 1) - h n := sub_pos.mpr (h_strictMono (Nat.lt_succ_self n))
      have h3 : 0 < (if hn0 : n = 0 then (1 / 4 : ℝ) else h n - h (n - 1)) := by
        split_ifs with hn0
        · norm_num
        · exact sub_pos.mpr (h_strictMono (by omega))
      positivity
    let W : Set (layers U) :=
      {w | |w.val.1 - ((k : ℝ) + 1)⁻¹| < ε_r ∧ dist w.val.2 z.val.2 < δ}
    refine ⟨W, ?_, ?_, ?_⟩
    · rintro w ⟨hw1, hw2⟩
      have hwr : w.val.1 = ((k : ℝ) + 1)⁻¹ := by
        apply recip_sep k w.val.1 _ hw1
        rcases w.2 with ⟨h0, _⟩ | ⟨⟨j, hj⟩, _⟩
        · exact Or.inl h0
        · exact Or.inr ⟨j, hj⟩
      have hw_nU : w.val.2 ∉ U := by
        rcases w.2 with ⟨h0, _⟩ | ⟨_, hnU⟩
        · exfalso
          have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
          linarith [h0 ▸ hwr]
        · exact hnU
      refine Or.inr ⟨k, hwr, n, hnk, ?_⟩
      have hδ_14 : δ ≤ 1 / 8 := by
        have hmin : min (1 / 4 : ℝ) (min (1 - h n) (min (h (n + 1) - h n)
          (if hn0 : n = 0 then (1 / 4 : ℝ) else h n - h (n - 1)))) ≤ 1 / 4 := min_le_left _ _
        change min (1 / 4 : ℝ) (min (1 - h n) (min (h (n + 1) - h n)
          (if hn0 : n = 0 then (1 / 4 : ℝ) else h n - h (n - 1)))) / 2 ≤ 1 / 8
        linarith
      have hδ_hn1 : δ < h (n + 1) - h n := by
        have hmin : min (1 / 4 : ℝ) (min (1 - h n) (min (h (n + 1) - h n)
            (if hn0 : n = 0 then (1 / 4 : ℝ) else h n - h (n - 1)))) ≤ h (n + 1) - h n :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        have hp : 0 < h (n + 1) - h n := sub_pos.mpr (h_strictMono (Nat.lt_succ_self n))
        change _ / 2 < h (n + 1) - h n
        linarith
      have hδ_sep : δ < min (min 1 (h (n + 1) - h n))
          (if hn : n = 0 then (1 : ℝ) else min 1 (h n - h (n - 1))) := by
        refine lt_min (lt_min (by linarith) hδ_hn1) ?_
        split_ifs with hn0
        · linarith
        · refine lt_min (by linarith) ?_
          have hmin : min (1 / 4 : ℝ) (min (1 - h n) (min (h (n + 1) - h n)
              (if hn0 : n = 0 then (1 / 4 : ℝ) else h n - h (n - 1)))) ≤ h n - h (n - 1) := by
            refine (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ?_))
            rw [dif_neg hn0]
          have hp : 0 < h n - h (n - 1) := sub_pos.mpr (h_strictMono (by omega))
          change _ / 2 < h n - h (n - 1)
          linarith
      rw [Subtype.dist_eq] at hw2
      rcases w.val.2.2 with (hB | hPC) | hL
      · have hnot : ¬ (∀ m : ℕ, w.val.2.val.1 ≠ (m : ℝ) + 1) := fun hall =>
          hw_nU (Or.inl ⟨hB.2, hall⟩)
        push Not at hnot
        obtain ⟨m, hm⟩ := hnot
        have hw_Lm : w.val.2.val ∈ L m :=
          Or.inl ⟨hm, hB.2.symm.le, by linarith [hB.2, h_ge_half m]⟩
        by_cases hmn : n = m
        · subst hmn; exact hw_Lm
        · exfalso
          have hsep := L_sep_ne hmn hzn hw_Lm
          rw [dist_comm] at hsep
          linarith
      · exfalso
        have hdisty : |w.val.2.val.2 - z.val.2.val.2| < δ := by
          have := hw2
          rw [Prod.dist_eq, max_lt_iff] at this
          exact this.2
        rw [abs_lt] at hdisty
        have hz_le : z.val.2.val.2 ≤ h n := by
          rcases hzn with ⟨_, _, h3⟩ | ⟨_, _, h3⟩
          · exact h3
          · exact h3.le
        have hδ_1hn : δ < 1 - h n := by
          have hmin : min (1 / 4 : ℝ) (min (1 - h n) (min (h (n + 1) - h n)
              (if hn0 : n = 0 then (1 / 4 : ℝ) else h n - h (n - 1)))) ≤ 1 - h n :=
            (min_le_right _ _).trans (min_le_left _ _)
          have hp : 0 < 1 - h n := by linarith [h_lt_one n]
          change _ / 2 < 1 - h n
          linarith
        linarith [hPC.2.1]
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hL
        by_cases hmn : n = m
        · subst hmn; exact hm
        · exfalso
          have hsep := L_sep_ne hmn hzn hm
          rw [dist_comm] at hsep
          linarith
    · have hc1 : Continuous (fun w : layers U => w.val.1) :=
        continuous_fst.comp continuous_subtype_val
      have hc2 : Continuous (fun w : layers U => w.val.2) :=
        continuous_snd.comp continuous_subtype_val
      refine IsOpen.inter ?_ ?_
      · exact isOpen_lt ((continuous_sub_right (((k : ℝ) + 1)⁻¹)).comp hc1 |>.abs) continuous_const
      · exact isOpen_lt (hc2.dist continuous_const) continuous_const
    · refine ⟨?_, ?_⟩
      · rw [hzk]; simp [hε_r]
      · simp [hδ_pos]

lemma isClosed_A : IsClosed A_set := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz
  rcases z.2 with ⟨hz0, hz_cl⟩ | ⟨⟨k, hzk⟩, hz_nU⟩
  · have hne0 : z.val.2.val.2 ≠ 0 := fun h0 => hz (Or.inl ⟨hz0, h0⟩)
    have hge2 : 2 ≤ z.val.2.val.2 := by
      rw [mem_closure_U_iff] at hz_cl
      exact hz_cl.resolve_left hne0
    let W : Set (layers U) := {w | 3 / 2 < w.val.2.val.2}
    refine ⟨W, ?_, ?_, ?_⟩
    · intro w hw hwa
      rcases hwa with ⟨_, hw0⟩ | ⟨k, _, n, _, hwL⟩
      · linarith [show (3 / 2 : ℝ) < w.val.2.val.2 from hw]
      · have hw_le : w.val.2.val.2 ≤ h n := by
          rcases hwL with ⟨_, _, h3⟩ | ⟨_, _, h3⟩
          · exact h3
          · exact h3.le
        linarith [show (3 / 2 : ℝ) < w.val.2.val.2 from hw, h_lt_one n]
    · have hc2y : Continuous (fun w : layers U => w.val.2.val.2) :=
        continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
      exact isOpen_lt continuous_const hc2y
    · change (3 / 2 : ℝ) < z.val.2.val.2
      linarith
  · let ε_r : ℝ := (((k : ℝ) + 1) * ((k : ℝ) + 2) * 2)⁻¹
    have hε_r : 0 < ε_r := by positivity
    let Sk : Set (ℝ × ℝ) := ⋃ n ∈ Finset.range (k + 1), L n
    have hSk_closed : IsClosed Sk :=
      isClosed_biUnion_finset (fun n _ => isClosed_L n)
    have hz_not_Sk : z.val.2.val ∉ Sk := by
      intro hmem
      simp only [Sk, Set.mem_iUnion, Finset.mem_range, exists_prop] at hmem
      obtain ⟨n, hnk, hnL⟩ := hmem
      exact hz (Or.inr ⟨k, hzk, n, Nat.lt_succ_iff.mp hnk, hnL⟩)
    let W : Set (layers U) :=
      {w | |w.val.1 - ((k : ℝ) + 1)⁻¹| < ε_r ∧ w.val.2.val ∉ Sk}
    refine ⟨W, ?_, ?_, ?_⟩
    · rintro w ⟨hw1, hw2⟩ hwa
      have hwr : w.val.1 = ((k : ℝ) + 1)⁻¹ := by
        apply recip_sep k w.val.1 _ hw1
        rcases w.2 with ⟨h0, _⟩ | ⟨⟨j, hj⟩, _⟩
        · exact Or.inl h0
        · exact Or.inr ⟨j, hj⟩
      rcases hwa with ⟨hw0, _⟩ | ⟨k', hwk', n, hnk', hwL⟩
      · have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
        linarith [hw0 ▸ hwr]
      · have hkk' : k' = k := by
          have heq : ((k' : ℝ) + 1)⁻¹ = ((k : ℝ) + 1)⁻¹ := hwk'.symm.trans hwr
          have heq2 : (k' : ℝ) + 1 = (k : ℝ) + 1 := inv_inj.mp heq
          exact_mod_cast (by linarith : (k' : ℝ) = (k : ℝ))
        subst hkk'
        apply hw2
        simp only [Sk, Set.mem_iUnion, Finset.mem_range, exists_prop]
        exact ⟨n, Nat.lt_succ_of_le hnk', hwL⟩
    · have hc1 : Continuous (fun w : layers U => w.val.1) :=
        continuous_fst.comp continuous_subtype_val
      have hc2 : Continuous (fun w : layers U => w.val.2.val) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      refine IsOpen.inter ?_ ?_
      · exact isOpen_lt ((continuous_sub_right (((k : ℝ) + 1)⁻¹)).comp hc1 |>.abs) continuous_const
      · exact hSk_closed.isOpen_compl.preimage hc2
    · refine ⟨?_, hz_not_Sk⟩
      rw [hzk]; simp [hε_r]

end OMA.S_mo_291783_proof

theorem OMA.solution : type_of% @OMA.S_mo_291783.main := by
  intro hAll
  have hSub := hAll OMA.S_mo_291783_proof.XSpace OMA.S_mo_291783_proof.U
    OMA.S_mo_291783_proof.isOpen_U OMA.S_mo_291783_proof.A_set
    ⟨OMA.S_mo_291783_proof.isClosed_A, OMA.S_mo_291783_proof.isOpen_A⟩
  have hp10 : ((1 : ℝ), (0 : ℝ)) ∈ OMA.S_mo_291783_proof.XSet :=
    Or.inl (Or.inl ⟨le_rfl, rfl⟩)
  let x10 : OMA.S_mo_291783_proof.XSpace := ⟨((1 : ℝ), (0 : ℝ)), hp10⟩
  have hx10_cl : x10 ∈ closure OMA.S_mo_291783_proof.U :=
    (OMA.S_mo_291783_proof.mem_closure_U_iff x10).mpr (Or.inl rfl)
  let z10 : OMA.S_mo_291783.layers OMA.S_mo_291783_proof.U :=
    ⟨(0, x10), Or.inl ⟨rfl, hx10_cl⟩⟩
  have hz10_A : z10 ∈ OMA.S_mo_291783_proof.A_set := Or.inl ⟨rfl, rfl⟩
  have hz10_base : z10 ∈ OMA.S_mo_291783.base OMA.S_mo_291783_proof.U := rfl
  have hbase_sub : OMA.S_mo_291783.base OMA.S_mo_291783_proof.U ⊆ OMA.S_mo_291783_proof.A_set :=
    hSub ⟨z10, hz10_A, hz10_base⟩
  have hp02 : ((0 : ℝ), (2 : ℝ)) ∈ OMA.S_mo_291783_proof.XSet :=
    Or.inl (Or.inr ⟨rfl, by norm_num, by norm_num⟩)
  let x02 : OMA.S_mo_291783_proof.XSpace := ⟨((0 : ℝ), (2 : ℝ)), hp02⟩
  have hx02_cl : x02 ∈ closure OMA.S_mo_291783_proof.U :=
    (OMA.S_mo_291783_proof.mem_closure_U_iff x02).mpr (Or.inr le_rfl)
  let z02 : OMA.S_mo_291783.layers OMA.S_mo_291783_proof.U :=
    ⟨(0, x02), Or.inl ⟨rfl, hx02_cl⟩⟩
  have hz02_base : z02 ∈ OMA.S_mo_291783.base OMA.S_mo_291783_proof.U := rfl
  have hz02_A := hbase_sub hz02_base
  rcases hz02_A with ⟨_, h0⟩ | ⟨k, hk, _⟩
  · change (2 : ℝ) = 0 at h0
    norm_num at h0
  · change (0 : ℝ) = ((k : ℝ) + 1)⁻¹ at hk
    have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    linarith
