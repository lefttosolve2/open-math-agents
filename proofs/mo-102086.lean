import OMAStatements.S_mo_102086

open BigOperators

namespace OMA.Mo102086Proof

open OMA.S_mo_102086

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; simp; tauto
  · rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

private lemma card_ne_fin {q : ℕ} (a : Fin q) :
    (Finset.univ.filter (fun x : Fin q => x ≠ a)).card = q - 1 := by
  have h : Finset.univ.filter (fun x : Fin q => x ≠ a) = Finset.univ.erase a := by
    ext x; simp
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

private lemma card_ne_two_fin {q : ℕ} {a b : Fin q} (hab : a ≠ b) :
    (Finset.univ.filter (fun x : Fin q => x ≠ a ∧ x ≠ b)).card = q - 2 := by
  have h : Finset.univ.filter (fun x : Fin q => x ≠ a ∧ x ≠ b) =
      (Finset.univ.erase a).erase b := by
    ext x; simp [and_comm]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [h, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Number of words at exact Hamming distance `d` from a fixed word `w` equals `shellSize`. -/
private lemma card_shell {q length : ℕ} (w : Word q length) (d : ℕ) :
    (Finset.univ.filter (fun u : Word q length => hammingDist u w = d)).card =
      shellSize q length d := by
  let supp : Word q length → Finset (Fin length) := fun u =>
    Finset.univ.filter (fun k => u k ≠ w k)
  have hdist : ∀ u : Word q length, hammingDist u w = (supp u).card := fun _ => rfl
  let fiber : Finset (Fin length) → Finset (Word q length) := fun S =>
    Finset.univ.filter (fun u : Word q length => supp u = S)
  have hpart : Finset.univ.filter (fun u : Word q length => hammingDist u w = d) =
      (Finset.powersetCard d (Finset.univ : Finset (Fin length))).biUnion fiber := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ, fiber, hdist]
    constructor
    · intro h; exact ⟨supp u, h, rfl⟩
    · rintro ⟨S, hS, rfl⟩; exact hS
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.powersetCard d (Finset.univ : Finset (Fin length))) : Set (Finset (Fin length)))
      fiber := by
    intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    exact hne (hu1.symm.trans hu2)
  rw [hpart, Finset.card_biUnion hdisj]
  have hfiber_card : ∀ S ∈ Finset.powersetCard d (Finset.univ : Finset (Fin length)),
      (fiber S).card = (q - 1) ^ d := by
    intro S hS
    have hScard : S.card = d := (Finset.mem_powersetCard.mp hS).2
    let choices : (k : Fin length) → Finset (Fin q) := fun k =>
      if k ∈ S then Finset.univ.filter (fun x : Fin q => x ≠ w k) else {w k}
    have hfiber_eq : fiber S = Fintype.piFinset choices := by
      ext u
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        choices, supp]
      constructor
      · intro h k
        by_cases hk : k ∈ S
        · rw [if_pos hk, Finset.mem_filter]
          have hmem : k ∈ Finset.univ.filter (fun k => u k ≠ w k) := h.symm ▸ hk
          exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩
        · rw [if_neg hk, Finset.mem_singleton]
          by_contra hne
          have hmem : k ∈ Finset.univ.filter (fun k => u k ≠ w k) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          exact hk (h ▸ hmem)
      · intro h
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hk := h k
        by_cases hmem : k ∈ S
        · rw [if_pos hmem, Finset.mem_filter] at hk
          exact ⟨fun _ => hmem, fun _ => hk.2⟩
        · rw [if_neg hmem, Finset.mem_singleton] at hk
          exact ⟨fun hne => absurd hk hne, fun h => absurd h hmem⟩
    rw [hfiber_eq, Fintype.card_piFinset]
    have hprod : ∏ k : Fin length, (choices k).card =
        ∏ k : Fin length, (if k ∈ S then q - 1 else 1) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k ∈ S
      · simp [choices, hk, card_ne_fin]
      · simp [choices, hk]
    rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hfilt : (Finset.univ.filter (fun k : Fin length => k ∈ S)) = S := by
      ext k; simp
    rw [hfilt, hScard]
  rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rfl

/-- Number of words within Hamming distance `radius` of a fixed word `w` equals `ballVolume`. -/
private lemma card_ball {q length radius : ℕ} (w : Word q length) :
    (Finset.univ.filter (fun u : Word q length => hammingDist u w ≤ radius)).card =
      ballVolume q length radius := by
  have hpart : Finset.univ.filter (fun u : Word q length => hammingDist u w ≤ radius) =
      (Finset.range (min length radius + 1)).biUnion
        (fun d => Finset.univ.filter (fun u : Word q length => hammingDist u w = d)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro h
      have hlen : hammingDist u w ≤ length := by
        simpa using hammingDist_le_card_fintype (x := u) (y := w)
      exact ⟨hammingDist u w, by omega, rfl⟩
    · rintro ⟨d, hd, rfl⟩; omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (min length radius + 1)) : Set ℕ)
      (fun d => Finset.univ.filter (fun u : Word q length => hammingDist u w = d)) := by
    intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  rw [hpart, Finset.card_biUnion hdisj]
  unfold ballVolume
  refine Finset.sum_congr rfl fun d _ => card_shell w d

/-- Ball volume on an arbitrary finite index set `A` of cardinality `m`. -/
private lemma card_ball_subtype {q length radius : ℕ} (A : Finset (Fin length))
    (w : Word q length) :
    (Finset.univ.filter (fun u : (k : A) → Fin q =>
      (Finset.univ.filter (fun k : A => u k ≠ w k.1)).card ≤ radius)).card =
      ballVolume q A.card radius := by
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let w' : Word q A.card := fun i => w (e i).1
  let φ : ((k : A) → Fin q) ≃ Word q A.card := Equiv.piCongrLeft' (fun _ => Fin q) e.symm
  have hφ_apply : ∀ (u : (k : A) → Fin q) (i : Fin A.card), φ u i = u (e i) := fun _ _ => rfl
  have hbij : (Finset.univ.filter (fun u : (k : A) → Fin q =>
      (Finset.univ.filter (fun k : A => u k ≠ w k.1)).card ≤ radius)).card =
      (Finset.univ.filter (fun v : Word q A.card => hammingDist v w' ≤ radius)).card := by
    refine Finset.card_bij (fun u _ => φ u) (fun u hu => ?_) (fun u₁ _ u₂ _ h => φ.injective h)
      (fun v hv => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hcard_eq : (Finset.univ.filter (fun i : Fin A.card => φ u i ≠ w' i)).card =
          (Finset.univ.filter (fun k : A => u k ≠ w k.1)).card := by
        refine Finset.card_bij (fun i _ => e i) (fun i hi => ?_)
          (fun i₁ _ i₂ _ h => e.injective h) (fun k hk => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hφ_apply, w'] at hi ⊢
          exact hi
        · refine ⟨e.symm k, ?_, e.apply_symm_apply k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hφ_apply, w',
            e.apply_symm_apply] at hk ⊢
          exact hk
      change (Finset.univ.filter (fun i : Fin A.card => φ u i ≠ w' i)).card ≤ radius
      rw [hcard_eq]
      exact hu
    · refine ⟨φ.symm v, ?_, φ.apply_symm_apply v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hcard_eq : (Finset.univ.filter (fun k : A => φ.symm v k ≠ w k.1)).card =
          (Finset.univ.filter (fun i : Fin A.card => v i ≠ w' i)).card := by
        refine Finset.card_bij (fun k _ => e.symm k) (fun k hk => ?_)
          (fun k₁ _ k₂ _ h => e.symm.injective h) (fun i hi => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, w'] at hk ⊢
          have : φ.symm v (e (e.symm k)) = v (e.symm k) := by
            have := congr_fun (φ.apply_symm_apply v) (e.symm k)
            rwa [hφ_apply] at this
          rw [e.apply_symm_apply] at this ⊢
          rwa [← this]
        · refine ⟨e i, ?_, e.symm_apply_apply i⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, w'] at hi ⊢
          have : φ.symm v (e i) = v i := by
            have := congr_fun (φ.apply_symm_apply v) i
            rwa [hφ_apply] at this
          rwa [this]
      rw [hcard_eq]
      exact hv
  rw [hbij, card_ball]

/-- Number of words within Hamming distance `radius` of both `w₁` and `w₂` (with `hammingDist w₁ w₂ = d`)
equals `intersectionVolume`. -/
private lemma card_inter_balls {q length radius d : ℕ} {w₁ w₂ : Word q length}
    (hd : hammingDist w₁ w₂ = d) :
    (Finset.univ.filter (fun c : Word q length =>
      hammingDist c w₁ ≤ radius ∧ hammingDist c w₂ ≤ radius)).card =
      intersectionVolume q length radius d := by
  let D : Finset (Fin length) := Finset.univ.filter (fun k => w₁ k ≠ w₂ k)
  let A : Finset (Fin length) := Dᶜ
  have hD_card : D.card = d := hd
  have hA_card : A.card = length - d := by
    rw [Finset.card_compl, Fintype.card_fin, hD_card]
  have hA_eq : ∀ k ∈ A, w₁ k = w₂ k := by
    intro k hk
    have hnot : k ∉ D := Finset.mem_compl.mp hk
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    exact hnot
  have hD_ne : ∀ k ∈ D, w₁ k ≠ w₂ k := fun k hk => (Finset.mem_filter.mp hk).2
  -- Split hammingDist along D and A
  have hdist_split : ∀ (c : Word q length),
      hammingDist c w₁ = (D.filter (fun k => c k ≠ w₁ k)).card + (A.filter (fun k => c k ≠ w₁ k)).card ∧
      hammingDist c w₂ = (D.filter (fun k => c k ≠ w₂ k)).card + (A.filter (fun k => c k ≠ w₁ k)).card := by
    intro c
    have h1 : Finset.univ.filter (fun k => c k ≠ w₁ k) =
        D.filter (fun k => c k ≠ w₁ k) ∪ A.filter (fun k => c k ≠ w₁ k) := by
      ext k; simp [A]; tauto
    have h2 : Finset.univ.filter (fun k => c k ≠ w₂ k) =
        D.filter (fun k => c k ≠ w₂ k) ∪ A.filter (fun k => c k ≠ w₁ k) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hk : k ∈ D
      · simp [hk, A]
      · have hkA : k ∈ A := Finset.mem_compl.mpr hk
        simp [hk, hkA, hA_eq k hkA]
    have hd1 : Disjoint (D.filter (fun k => c k ≠ w₁ k)) (A.filter (fun k => c k ≠ w₁ k)) :=
      Finset.disjoint_filter_filter disjoint_compl_right
    have hd2 : Disjoint (D.filter (fun k => c k ≠ w₂ k)) (A.filter (fun k => c k ≠ w₁ k)) :=
      Finset.disjoint_filter_filter disjoint_compl_right
    exact ⟨by change (Finset.univ.filter _).card = _; rw [h1, Finset.card_union_of_disjoint hd1],
           by change (Finset.univ.filter _).card = _; rw [h2, Finset.card_union_of_disjoint hd2]⟩
  -- For each c, let S1 c = {k ∈ D | c k = w₁ k} and S2 c = {k ∈ D | c k = w₂ k}
  let S1 : Word q length → Finset (Fin length) := fun c => D.filter (fun k => c k = w₁ k)
  let S2 : Word q length → Finset (Fin length) := fun c => D.filter (fun k => c k = w₂ k)
  have hS12_disj : ∀ c, Disjoint (S1 c) (S2 c) := by
    intro c
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [S1, S2, Finset.mem_filter] at h1 h2
    exact hD_ne k h1.1 (h1.2.symm.trans h2.2)
  have hD_diff1 : ∀ c, (D.filter (fun k => c k ≠ w₁ k)).card = d - (S1 c).card := by
    intro c
    have hu := card_filter_add_not D (fun k => c k = w₁ k)
    rw [hD_card] at hu
    change (S1 c).card + (D.filter (fun k => c k ≠ w₁ k)).card = d at hu
    omega
  have hD_diff2 : ∀ c, (D.filter (fun k => c k ≠ w₂ k)).card = d - (S2 c).card := by
    intro c
    have hu := card_filter_add_not D (fun k => c k = w₂ k)
    rw [hD_card] at hu
    change (S2 c).card + (D.filter (fun k => c k ≠ w₂ k)).card = d at hu
    omega
  have hcond_iff : ∀ c : Word q length,
      (hammingDist c w₁ ≤ radius ∧ hammingDist c w₂ ≤ radius) ↔
        d - min (S1 c).card (S2 c).card ≤ radius ∧
        (A.filter (fun k => c k ≠ w₁ k)).card ≤ radius - (d - min (S1 c).card (S2 c).card) := by
    intro c
    obtain ⟨h1, h2⟩ := hdist_split c
    rw [h1, h2, hD_diff1 c, hD_diff2 c]
    have hle1 : (S1 c).card ≤ d := by rw [← hD_card]; exact Finset.card_filter_le _ _
    have hle2 : (S2 c).card ≤ d := by rw [← hD_card]; exact Finset.card_filter_le _ _
    omega
  -- Partition by i = (S1 c).card and j = (S2 c).card
  let target : Finset (Word q length) :=
    Finset.univ.filter (fun c : Word q length => hammingDist c w₁ ≤ radius ∧ hammingDist c w₂ ≤ radius)
  let piece : ℕ → ℕ → Finset (Word q length) := fun i j =>
    target.filter (fun c => (S1 c).card = i ∧ (S2 c).card = j)
  have htarget_part : target =
      (Finset.range (d + 1)).biUnion fun i =>
        (Finset.range (d - i + 1)).biUnion fun j => piece i j := by
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_range, piece, Finset.mem_filter]
    constructor
    · intro hc
      have hdisj_c := hS12_disj c
      have hsub : S1 c ∪ S2 c ⊆ D :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hsum_le : (S1 c).card + (S2 c).card ≤ d := by
        rw [← Finset.card_union_of_disjoint hdisj_c, ← hD_card]
        exact Finset.card_le_card hsub
      exact ⟨(S1 c).card, by omega, (S2 c).card, by omega, hc, rfl, rfl⟩
    · rintro ⟨i, _, j, _, hc, _, _⟩; exact hc
  have hdisj_i : Set.PairwiseDisjoint (↑(Finset.range (d + 1)) : Set ℕ)
      (fun i => (Finset.range (d - i + 1)).biUnion fun j => piece i j) := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_biUnion, piece, Finset.mem_filter] at h1 h2
    obtain ⟨_, _, _, hi1, _⟩ := h1
    obtain ⟨_, _, _, hi2, _⟩ := h2
    exact hne (hi1.symm.trans hi2)
  have hdisj_j : ∀ i, Set.PairwiseDisjoint (↑(Finset.range (d - i + 1)) : Set ℕ) (piece i) := by
    intro i j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [piece, Finset.mem_filter] at h1 h2
    exact hne (h1.2.2.symm.trans h2.2.2)
  change target.card = intersectionVolume q length radius d
  rw [htarget_part, Finset.card_biUnion hdisj_i]
  unfold intersectionVolume
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.card_biUnion (hdisj_j i)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hij_le : i + j ≤ d := by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
  by_cases hrad : d - min i j ≤ radius
  · rw [if_pos hrad]
    -- Partition piece i j by the pair (T1, T2) = (S1 c, S2 c)
    let subpiece : Finset (Fin length) → Finset (Fin length) → Finset (Word q length) :=
      fun T1 T2 => target.filter (fun c => S1 c = T1 ∧ S2 c = T2)
    have hpiece_part : piece i j =
        (D.powersetCard i).biUnion fun T1 =>
          ((D \ T1).powersetCard j).biUnion fun T2 => subpiece T1 T2 := by
      ext c
      simp only [piece, subpiece, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter]
      constructor
      · rintro ⟨hc, h1, h2⟩
        refine ⟨S1 c, ⟨Finset.filter_subset _ _, h1⟩, S2 c, ⟨?_, h2⟩, hc, rfl, rfl⟩
        intro k hk
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hk).1,
          Finset.disjoint_right.mp (hS12_disj c) hk⟩
      · rintro ⟨T1, ⟨_, hT1⟩, T2, ⟨_, hT2⟩, hc, rfl, rfl⟩
        exact ⟨hc, hT1, hT2⟩
    have hdisj_T1 : Set.PairwiseDisjoint (↑(D.powersetCard i) : Set (Finset (Fin length)))
        (fun T1 => ((D \ T1).powersetCard j).biUnion fun T2 => subpiece T1 T2) := by
      intro T1 _ T1' _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c h1 h2
      simp only [Finset.mem_biUnion, subpiece, Finset.mem_filter] at h1 h2
      obtain ⟨_, _, _, h1eq, _⟩ := h1
      obtain ⟨_, _, _, h2eq, _⟩ := h2
      exact hne (h1eq.symm.trans h2eq)
    have hdisj_T2 : ∀ T1, Set.PairwiseDisjoint
        (↑((D \ T1).powersetCard j) : Set (Finset (Fin length))) (subpiece T1) := by
      intro T1 T2 _ T2' _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c h1 h2
      simp only [subpiece, Finset.mem_filter] at h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)
    rw [hpiece_part, Finset.card_biUnion hdisj_T1]
    have hsubpiece_card : ∀ T1 ∈ D.powersetCard i, ∀ T2 ∈ (D \ T1).powersetCard j,
        (subpiece T1 T2).card =
          (q - 2) ^ (d - i - j) * ballVolume q (length - d) (radius - (d - min i j)) := by
      intro T1 hT1 T2 hT2
      obtain ⟨hT1_sub, hT1_card⟩ := Finset.mem_powersetCard.mp hT1
      obtain ⟨hT2_sub, hT2_card⟩ := Finset.mem_powersetCard.mp hT2
      have hT12_disj : Disjoint T1 T2 :=
        Finset.disjoint_left.mpr fun k hk1 hk2 => (Finset.mem_sdiff.mp (hT2_sub hk2)).2 hk1
      have hT2_subD : T2 ⊆ D := Finset.Subset.trans hT2_sub Finset.sdiff_subset
      -- Product decomposition into D-part and A-part
      let Dchoices : (k : D) → Finset (Fin q) := fun k =>
        if k.1 ∈ T1 then {w₁ k.1}
        else if k.1 ∈ T2 then {w₂ k.1}
        else Finset.univ.filter (fun x : Fin q => x ≠ w₁ k.1 ∧ x ≠ w₂ k.1)
      let Dvalid : Finset ((k : D) → Fin q) := Fintype.piFinset Dchoices
      let Avalid : Finset ((k : A) → Fin q) :=
        Finset.univ.filter (fun u : (k : A) → Fin q =>
          (Finset.univ.filter (fun k : A => u k ≠ w₁ k.1)).card ≤ radius - (d - min i j))
      have hbij : (subpiece T1 T2).card = (Dvalid ×ˢ Avalid).card := by
        refine Finset.card_bij
          (fun c _ => (fun k : D => c k.1, fun k : A => c k.1))
          (fun c hc => ?_) (fun c₁ _ c₂ _ heq => ?_) (fun p hp => ?_)
        · simp only [subpiece, target, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          obtain ⟨hball, hS1_eq, hS2_eq⟩ := hc
          have hcond := (hcond_iff c).mp hball
          rw [hS1_eq, hS2_eq, hT1_card, hT2_card] at hcond
          refine Finset.mem_product.mpr ⟨?_, ?_⟩
          · rw [Fintype.mem_piFinset]
            intro k
            simp only [Dchoices]
            by_cases hk1 : k.1 ∈ T1
            · rw [if_pos hk1, Finset.mem_singleton]
              have : k.1 ∈ S1 c := hS1_eq.symm ▸ hk1
              exact (Finset.mem_filter.mp this).2
            · rw [if_neg hk1]
              by_cases hk2 : k.1 ∈ T2
              · rw [if_pos hk2, Finset.mem_singleton]
                have : k.1 ∈ S2 c := hS2_eq.symm ▸ hk2
                exact (Finset.mem_filter.mp this).2
              · rw [if_neg hk2, Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_, ?_⟩
                · intro heq
                  exact hk1 (hS1_eq ▸ Finset.mem_filter.mpr ⟨k.2, heq⟩)
                · intro heq
                  exact hk2 (hS2_eq ▸ Finset.mem_filter.mpr ⟨k.2, heq⟩)
          · simp only [Avalid, Finset.mem_filter, Finset.mem_univ, true_and]
            have hcard_A : (Finset.univ.filter (fun k : A => c k.1 ≠ w₁ k.1)).card =
                (A.filter (fun k => c k ≠ w₁ k)).card := by
              refine Finset.card_bij (fun k _ => k.1)
                (fun k hk => Finset.mem_filter.mpr ⟨k.2, (Finset.mem_filter.mp hk).2⟩)
                (fun k₁ _ k₂ _ h => Subtype.ext h)
                (fun k hk => ⟨⟨k, (Finset.mem_filter.mp hk).1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, rfl⟩)
            rw [hcard_A]
            exact hcond.2
        · funext k
          by_cases hk : k ∈ D
          · exact congr_fun (Prod.mk.inj heq).1 ⟨k, hk⟩
          · exact congr_fun (Prod.mk.inj heq).2 ⟨k, Finset.mem_compl.mpr hk⟩
        · rcases p with ⟨uD, uA⟩
          obtain ⟨huD, huA⟩ := Finset.mem_product.mp hp
          rw [Fintype.mem_piFinset] at huD
          simp only [Avalid, Finset.mem_filter, Finset.mem_univ, true_and] at huA
          let c : Word q length := fun k =>
            if hk : k ∈ D then uD ⟨k, hk⟩ else uA ⟨k, Finset.mem_compl.mpr hk⟩
          refine ⟨c, ?_, ?_⟩
          · have hS1_eq : S1 c = T1 := by
              ext k
              simp only [S1, Finset.mem_filter]
              constructor
              · rintro ⟨hkD, hck⟩
                have hmem := huD ⟨k, hkD⟩
                simp only [c, dif_pos hkD] at hck
                simp only [Dchoices] at hmem
                by_cases hk1 : k ∈ T1
                · exact hk1
                · rw [if_neg hk1] at hmem
                  by_cases hk2 : k ∈ T2
                  · rw [if_pos hk2, Finset.mem_singleton] at hmem
                    exact absurd (hck.symm.trans hmem) (hD_ne k hkD)
                  · rw [if_neg hk2, Finset.mem_filter] at hmem
                    exact absurd hck hmem.2.1
              · intro hk1
                have hkD : k ∈ D := hT1_sub hk1
                refine ⟨hkD, ?_⟩
                have hmem := huD ⟨k, hkD⟩
                simp only [Dchoices, if_pos hk1, Finset.mem_singleton] at hmem
                simp only [c, dif_pos hkD, hmem]
            have hS2_eq : S2 c = T2 := by
              ext k
              simp only [S2, Finset.mem_filter]
              constructor
              · rintro ⟨hkD, hck⟩
                have hmem := huD ⟨k, hkD⟩
                simp only [c, dif_pos hkD] at hck
                simp only [Dchoices] at hmem
                by_cases hk1 : k ∈ T1
                · rw [if_pos hk1, Finset.mem_singleton] at hmem
                  exact absurd (hmem.symm.trans hck) (hD_ne k hkD)
                · rw [if_neg hk1] at hmem
                  by_cases hk2 : k ∈ T2
                  · exact hk2
                  · rw [if_neg hk2, Finset.mem_filter] at hmem
                    exact absurd hck hmem.2.2
              · intro hk2
                have hkD : k ∈ D := hT2_subD hk2
                have hk1 : k ∉ T1 := Finset.disjoint_right.mp hT12_disj hk2
                refine ⟨hkD, ?_⟩
                have hmem := huD ⟨k, hkD⟩
                simp only [Dchoices, if_neg hk1, if_pos hk2, Finset.mem_singleton] at hmem
                simp only [c, dif_pos hkD, hmem]
            have hcard_A : (A.filter (fun k => c k ≠ w₁ k)).card =
                (Finset.univ.filter (fun k : A => uA k ≠ w₁ k.1)).card := by
              refine Finset.card_bij (fun k hk => ⟨k, (Finset.mem_filter.mp hk).1⟩)
                (fun k hk => ?_) (fun k₁ _ k₂ _ h => congr_arg Subtype.val h) (fun k hk => ?_)
              · have hkA : k ∈ A := (Finset.mem_filter.mp hk).1
                have hkD : k ∉ D := Finset.mem_compl.mp hkA
                have hne := (Finset.mem_filter.mp hk).2
                simp only [c, dif_neg hkD] at hne
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
              · have hkD : k.1 ∉ D := Finset.mem_compl.mp k.2
                have hne := (Finset.mem_filter.mp hk).2
                refine ⟨k.1, Finset.mem_filter.mpr ⟨k.2, ?_⟩, Subtype.eta k k.2⟩
                simp only [c, dif_neg hkD]
                exact hne
            simp only [subpiece, target, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨(hcond_iff c).mpr ?_, hS1_eq, hS2_eq⟩
            rw [hS1_eq, hS2_eq, hT1_card, hT2_card, hcard_A]
            exact ⟨hrad, huA⟩
          · ext k
            · simp [c, k.2]
            · have hkD : k.1 ∉ D := Finset.mem_compl.mp k.2
              simp [c, hkD]
      rw [hbij, Finset.card_product]
      have hDvalid_card : Dvalid.card = (q - 2) ^ (d - i - j) := by
        rw [Fintype.card_piFinset]
        have hprod : ∏ k : D, (Dchoices k).card =
            ∏ k : D, (if k.1 ∈ T1 ∪ T2 then 1 else q - 2) := by
          refine Finset.prod_congr rfl fun k _ => ?_
          by_cases hk1 : k.1 ∈ T1
          · simp [Dchoices, hk1]
          · by_cases hk2 : k.1 ∈ T2
            · simp [Dchoices, hk1, hk2]
            · simp [Dchoices, hk1, hk2, card_ne_two_fin (hD_ne k.1 k.2)]
        rw [hprod, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
        have hrem_card : (Finset.univ.filter (fun k : D => k.1 ∉ T1 ∪ T2)).card = d - i - j := by
          have heq : (Finset.univ.filter (fun k : D => k.1 ∉ T1 ∪ T2)).card =
              (D \ (T1 ∪ T2)).card := by
            refine Finset.card_bij (fun k _ => k.1)
              (fun k hk => Finset.mem_sdiff.mpr ⟨k.2, (Finset.mem_filter.mp hk).2⟩)
              (fun k₁ _ k₂ _ h => Subtype.ext h)
              (fun k hk => ⟨⟨k, (Finset.mem_sdiff.mp hk).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hk).2⟩, rfl⟩)
          rw [heq, Finset.card_sdiff_of_subset (Finset.union_subset hT1_sub hT2_subD),
            Finset.card_union_of_disjoint hT12_disj, hD_card, hT1_card, hT2_card]
          omega
        rw [hrem_card]
      have hAvalid_card : Avalid.card = ballVolume q (length - d) (radius - (d - min i j)) := by
        rw [← hA_card]
        exact card_ball_subtype A w₁
      rw [hDvalid_card, hAvalid_card]
    have hsum_T1 : ∀ T1 ∈ D.powersetCard i,
        (((D \ T1).powersetCard j).biUnion (subpiece T1)).card =
          (d - i).choose j * (q - 2) ^ (d - i - j) *
            ballVolume q (length - d) (radius - (d - min i j)) := by
      intro T1 hT1
      rw [Finset.card_biUnion (hdisj_T2 T1)]
      rw [Finset.sum_congr rfl fun T2 hT2 => hsubpiece_card T1 hT1 T2 hT2]
      rw [Finset.sum_const, Finset.card_powersetCard,
        Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hT1).1,
        hD_card, (Finset.mem_powersetCard.mp hT1).2, smul_eq_mul, mul_assoc]
    rw [Finset.sum_congr rfl hsum_T1, Finset.sum_const, Finset.card_powersetCard, hD_card,
      smul_eq_mul]
    ring
  · rw [if_neg hrad]
    have hempty : piece i j = ∅ := by
      ext c
      simp only [piece, target, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨hball, h1, h2⟩
      have hcond := (hcond_iff c).mp hball
      rw [h1, h2] at hcond
      exact hrad hcond.1
    rw [hempty, Finset.card_empty]

end OMA.Mo102086Proof

open OMA.S_mo_102086 OMA.Mo102086Proof

theorem OMA.solution : type_of% @OMA.S_mo_102086.main := by
  intro q length radius draws hq
  dsimp only
  let Nnat : ℕ := q ^ length
  let Vnat : ℕ := ballVolume q length radius
  have hN_pos : 0 < Nnat := pow_pos hq length
  have hN_ne : (Nnat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN_pos)
  have hcard_word : Fintype.card (Word q length) = Nnat := by
    simp [Nnat]
  have hcard_sample : Fintype.card (Sample q length draws) = Nnat ^ draws := by
    simp [Nnat]
  have hV_le_N : Vnat ≤ Nnat := by
    have w0 : Word q length := fun _ => ⟨0, hq⟩
    calc
      Vnat = (Finset.univ.filter (fun u : Word q length => hammingDist u w0 ≤ radius)).card :=
        (card_ball w0).symm
      _ ≤ (Finset.univ : Finset (Word q length)).card := Finset.card_filter_le _ _
      _ = Nnat := by rw [Finset.card_univ, hcard_word]
  -- Number of uncovered words Y centers = Nnat - coveredSize radius centers
  let uncov (centers : Sample q length draws) : ℕ :=
    (Finset.univ.filter fun w : Word q length =>
      ∀ i : Fin draws, ¬ hammingDist (centers i) w ≤ radius).card
  have hcov_add_uncov : ∀ centers : Sample q length draws,
      coveredSize radius centers + uncov centers = Nnat := by
    intro centers
    have h1 := card_filter_add_not (Finset.univ : Finset (Word q length))
      (fun w => ∃ i : Fin draws, hammingDist (centers i) w ≤ radius)
    have h2 : Finset.univ.filter (fun w : Word q length =>
        ¬ ∃ i : Fin draws, hammingDist (centers i) w ≤ radius) =
        Finset.univ.filter (fun w : Word q length =>
          ∀ i : Fin draws, ¬ hammingDist (centers i) w ≤ radius) := by
      ext w; simp
    rw [h2, Finset.card_univ, hcard_word] at h1
    exact h1
  -- Average of uncov: E[Y] = N * miss^draws
  have hmean_uncov : uniformAverage (fun centers : Sample q length draws => (uncov centers : ℚ)) =
      (Nnat : ℚ) * (1 - (Vnat : ℚ) / (Nnat : ℚ)) ^ draws := by
    unfold uniformAverage
    rw [hcard_sample, Nat.cast_pow]
    have hsum_nat : ∑ centers : Sample q length draws, uncov centers =
        Nnat * (Nnat - Vnat) ^ draws := by
      have hrewrite : ∀ centers : Sample q length draws,
          uncov centers = ∑ w : Word q length,
            if (∀ i : Fin draws, ¬ hammingDist (centers i) w ≤ radius) then 1 else 0 :=
        fun centers => Finset.card_filter _ _
      simp_rw [hrewrite]
      rw [Finset.sum_comm]
      have hinner : ∀ w : Word q length,
          (∑ centers : Sample q length draws,
            if (∀ i : Fin draws, ¬ hammingDist (centers i) w ≤ radius) then 1 else 0) =
            (Nnat - Vnat) ^ draws := by
        intro w
        rw [← Finset.card_filter]
        let missSet : Finset (Word q length) :=
          Finset.univ.filter (fun u : Word q length => ¬ hammingDist u w ≤ radius)
        have hmiss_card : missSet.card = Nnat - Vnat := by
          have hu := card_filter_add_not (Finset.univ : Finset (Word q length))
            (fun u => hammingDist u w ≤ radius)
          rw [card_ball w, Finset.card_univ, hcard_word] at hu
          change Vnat + missSet.card = Nnat at hu
          omega
        have hpi : Finset.univ.filter (fun centers : Sample q length draws =>
            ∀ i : Fin draws, ¬ hammingDist (centers i) w ≤ radius) =
            Fintype.piFinset (fun _ : Fin draws => missSet) := by
          ext centers; simp [Fintype.mem_piFinset, missSet]
        rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          hmiss_card]
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, hcard_word, smul_eq_mul]
    have hsum_q : (∑ centers : Sample q length draws, (uncov centers : ℚ)) =
        (Nnat : ℚ) * ((Nnat : ℚ) - (Vnat : ℚ)) ^ draws := by
      have hcast : (∑ centers : Sample q length draws, (uncov centers : ℚ)) =
          ((∑ centers : Sample q length draws, uncov centers : ℕ) : ℚ) := by push_cast; rfl
      rw [hcast, hsum_nat]
      push_cast [Nat.cast_sub hV_le_N]
      rfl
    rw [hsum_q]
    have hfrac : (1 - (Vnat : ℚ) / (Nnat : ℚ)) = ((Nnat : ℚ) - (Vnat : ℚ)) / (Nnat : ℚ) := by
      field_simp [hN_ne]
    rw [hfrac, div_pow]
    field_simp [pow_ne_zero draws hN_ne]
  -- Mean of coveredSize = N * (1 - miss^draws)
  have hmean_cov : meanCoverage q length radius draws =
      (Nnat : ℚ) * (1 - (1 - (Vnat : ℚ) / (Nnat : ℚ)) ^ draws) := by
    have hsub : ∀ centers : Sample q length draws,
        (coveredSize radius centers : ℚ) = (Nnat : ℚ) - (uncov centers : ℚ) := by
      intro centers
      have h := congr_arg (Nat.cast (R := ℚ)) (hcov_add_uncov centers)
      push_cast at h
      linarith
    have havg_sub : meanCoverage q length radius draws =
        (Nnat : ℚ) - uniformAverage (fun centers : Sample q length draws => (uncov centers : ℚ)) := by
      unfold meanCoverage uniformAverage
      simp_rw [hsub]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div]
      have hcard_ne : (Fintype.card (Sample q length draws) : ℚ) ≠ 0 := by
        rw [hcard_sample]; exact Nat.cast_ne_zero.mpr (ne_of_gt (pow_pos hN_pos draws))
      rw [mul_div_cancel_left₀ _ hcard_ne]
    rw [havg_sub, hmean_uncov]
    ring
  -- Second moment of uncov: E[Y^2] = N * ∑ d, shellSize * (1 - (2V - I_d)/N)^draws
  have hsec_uncov : uniformAverage (fun centers : Sample q length draws => (uncov centers : ℚ) ^ 2) =
      (Nnat : ℚ) * ∑ d ∈ Finset.range (length + 1),
        (shellSize q length d : ℚ) *
          (1 - (2 * (Vnat : ℚ) - (intersectionVolume q length radius d : ℚ)) / (Nnat : ℚ)) ^ draws := by
    unfold uniformAverage
    rw [hcard_sample, Nat.cast_pow]
    have hsum_nat : ∑ centers : Sample q length draws, uncov centers ^ 2 =
        Nnat * ∑ d ∈ Finset.range (length + 1),
          shellSize q length d * (Nnat - (2 * Vnat - intersectionVolume q length radius d)) ^ draws := by
      have hsq : ∀ centers : Sample q length draws,
          uncov centers ^ 2 = ∑ w₁ : Word q length, ∑ w₂ : Word q length,
            if (∀ i : Fin draws, ¬ hammingDist (centers i) w₁ ≤ radius ∧
              ¬ hammingDist (centers i) w₂ ≤ radius) then 1 else 0 := by
        intro centers
        have h1 : uncov centers = ∑ w : Word q length,
            if (∀ i : Fin draws, ¬ hammingDist (centers i) w ≤ radius) then 1 else 0 :=
          Finset.card_filter _ _
        rw [sq, h1, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
        by_cases p1 : ∀ i : Fin draws, ¬ hammingDist (centers i) w₁ ≤ radius <;>
        by_cases p2 : ∀ i : Fin draws, ¬ hammingDist (centers i) w₂ ≤ radius
        · have p12 : ∀ i : Fin draws, ¬ hammingDist (centers i) w₁ ≤ radius ∧
              ¬ hammingDist (centers i) w₂ ≤ radius := fun i => ⟨p1 i, p2 i⟩
          rw [if_pos p1, if_pos p2, if_pos p12, mul_one]
        · have p12 : ¬ ∀ i : Fin draws, ¬ hammingDist (centers i) w₁ ≤ radius ∧
              ¬ hammingDist (centers i) w₂ ≤ radius := fun h => p2 fun i => (h i).2
          rw [if_pos p1, if_neg p2, if_neg p12, mul_zero]
        · have p12 : ¬ ∀ i : Fin draws, ¬ hammingDist (centers i) w₁ ≤ radius ∧
              ¬ hammingDist (centers i) w₂ ≤ radius := fun h => p1 fun i => (h i).1
          rw [if_neg p1, if_pos p2, if_neg p12, zero_mul]
        · have p12 : ¬ ∀ i : Fin draws, ¬ hammingDist (centers i) w₁ ≤ radius ∧
              ¬ hammingDist (centers i) w₂ ≤ radius := fun h => p1 fun i => (h i).1
          rw [if_neg p1, if_neg p2, if_neg p12, zero_mul]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      have hswap2 : ∀ w₁ : Word q length,
          (∑ centers : Sample q length draws, ∑ w₂ : Word q length,
            if (∀ i : Fin draws, ¬ hammingDist (centers i) w₁ ≤ radius ∧
              ¬ hammingDist (centers i) w₂ ≤ radius) then 1 else 0) =
          ∑ w₂ : Word q length,
            (Nnat - (2 * Vnat - intersectionVolume q length radius (hammingDist w₁ w₂))) ^ draws := by
        intro w₁
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        rw [← Finset.card_filter]
        let B1 := Finset.univ.filter (fun u : Word q length => hammingDist u w₁ ≤ radius)
        let B2 := Finset.univ.filter (fun u : Word q length => hammingDist u w₂ ≤ radius)
        let miss12 := (B1 ∪ B2)ᶜ
        have hmiss12_card : miss12.card =
            Nnat - (2 * Vnat - intersectionVolume q length radius (hammingDist w₁ w₂)) := by
          have hunion := Finset.card_union_add_card_inter B1 B2
          have hB1 : B1.card = Vnat := card_ball w₁
          have hB2 : B2.card = Vnat := card_ball w₂
          have hB12 : (B1 ∩ B2).card = intersectionVolume q length radius (hammingDist w₁ w₂) := by
            have heq : B1 ∩ B2 = Finset.univ.filter (fun u : Word q length =>
                hammingDist u w₁ ≤ radius ∧ hammingDist u w₂ ≤ radius) := by
              ext u; simp [B1, B2]
            rw [heq]
            exact card_inter_balls rfl
          have hcomp : miss12.card = Nnat - (B1 ∪ B2).card := by
            rw [Finset.card_compl, hcard_word]
          rw [hcomp]
          omega
        have hpi : Finset.univ.filter (fun centers : Sample q length draws =>
            ∀ i : Fin draws, ¬ hammingDist (centers i) w₁ ≤ radius ∧
              ¬ hammingDist (centers i) w₂ ≤ radius) =
            Fintype.piFinset (fun _ : Fin draws => miss12) := by
          ext centers
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
            miss12, Finset.mem_compl, Finset.mem_union, B1, B2, not_or]
        rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          hmiss12_card]
      simp_rw [hswap2]
      have hgroup : ∀ w₁ : Word q length,
          (∑ w₂ : Word q length,
            (Nnat - (2 * Vnat - intersectionVolume q length radius (hammingDist w₁ w₂))) ^ draws) =
          ∑ d ∈ Finset.range (length + 1),
            shellSize q length d * (Nnat - (2 * Vnat - intersectionVolume q length radius d)) ^ draws := by
        intro w₁
        have hpart : (Finset.univ : Finset (Word q length)) =
            (Finset.range (length + 1)).biUnion
              (fun d => Finset.univ.filter (fun w₂ : Word q length => hammingDist w₂ w₁ = d)) := by
          ext w₂
          simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
            true_and, true_iff]
          have hlen : hammingDist w₂ w₁ ≤ length := by
            simpa using hammingDist_le_card_fintype (x := w₂) (y := w₁)
          exact ⟨hammingDist w₂ w₁, by omega, rfl⟩
        have hdisj : Set.PairwiseDisjoint (↑(Finset.range (length + 1)) : Set ℕ)
            (fun d => Finset.univ.filter (fun w₂ : Word q length => hammingDist w₂ w₁ = d)) := by
          intro d₁ _ d₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro w₂ h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
        conv_lhs => rw [hpart]
        rw [Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl fun d _ => ?_
        have hcongr : ∀ w₂ ∈ Finset.univ.filter (fun w₂ : Word q length => hammingDist w₂ w₁ = d),
            (Nnat - (2 * Vnat - intersectionVolume q length radius (hammingDist w₁ w₂))) ^ draws =
            (Nnat - (2 * Vnat - intersectionVolume q length radius d)) ^ draws := by
          intro w₂ hw₂
          rw [hammingDist_comm, (Finset.mem_filter.mp hw₂).2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_shell w₁ d, smul_eq_mul]
      simp_rw [hgroup]
      rw [Finset.sum_const, Finset.card_univ, hcard_word, smul_eq_mul]
    -- Check cast of subtraction for every d with shellSize q length d > 0
    have hsum_q : (∑ centers : Sample q length draws, (uncov centers : ℚ) ^ 2) =
        (Nnat : ℚ) * ∑ d ∈ Finset.range (length + 1),
          (shellSize q length d : ℚ) *
            ((Nnat : ℚ) - (2 * (Vnat : ℚ) - (intersectionVolume q length radius d : ℚ))) ^ draws := by
      have hcast : (∑ centers : Sample q length draws, (uncov centers : ℚ) ^ 2) =
          ((∑ centers : Sample q length draws, uncov centers ^ 2 : ℕ) : ℚ) := by push_cast; rfl
      rw [hcast, hsum_nat]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hsh : shellSize q length d = 0
      · simp [hsh]
      · -- There exists a pair (w₁, w₂) at distance d, so I_d ≤ V ≤ 2V and 2V - I_d ≤ N
        have w₁ : Word q length := fun _ => ⟨0, hq⟩
        have hne : (Finset.univ.filter (fun w₂ : Word q length => hammingDist w₂ w₁ = d)).Nonempty := by
          rw [← Finset.card_pos, card_shell w₁ d]
          exact Nat.pos_of_ne_zero hsh
        obtain ⟨w₂, hw₂⟩ := hne
        have hd_eq : hammingDist w₂ w₁ = d := (Finset.mem_filter.mp hw₂).2
        let B1 := Finset.univ.filter (fun u : Word q length => hammingDist u w₂ ≤ radius)
        let B2 := Finset.univ.filter (fun u : Word q length => hammingDist u w₁ ≤ radius)
        have hB1 : B1.card = Vnat := card_ball w₂
        have hB2 : B2.card = Vnat := card_ball w₁
        have hB12 : (B1 ∩ B2).card = intersectionVolume q length radius d := by
          have heq : B1 ∩ B2 = Finset.univ.filter (fun u : Word q length =>
              hammingDist u w₂ ≤ radius ∧ hammingDist u w₁ ≤ radius) := by
            ext u; simp [B1, B2]
          rw [heq]
          exact card_inter_balls hd_eq
        have hunion := Finset.card_union_add_card_inter B1 B2
        have hunion_le : (B1 ∪ B2).card ≤ Nnat := by
          calc
            (B1 ∪ B2).card ≤ (Finset.univ : Finset (Word q length)).card :=
              Finset.card_le_card (Finset.subset_univ _)
            _ = Nnat := by rw [Finset.card_univ, hcard_word]
        have hI_le : intersectionVolume q length radius d ≤ 2 * Vnat := by omega
        have h2V_sub_le : 2 * Vnat - intersectionVolume q length radius d ≤ Nnat := by omega
        rw [Nat.cast_sub h2V_sub_le, Nat.cast_sub hI_le]
        push_cast
        rfl
    rw [hsum_q, mul_div_assoc, div_eq_mul_inv, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_assoc, ← div_eq_mul_inv]
    congr 1
    have hfrac : (1 - (2 * (Vnat : ℚ) - (intersectionVolume q length radius d : ℚ)) / (Nnat : ℚ)) =
        ((Nnat : ℚ) - (2 * (Vnat : ℚ) - (intersectionVolume q length radius d : ℚ))) / (Nnat : ℚ) := by
      field_simp [hN_ne]
    rw [hfrac, div_pow]
  -- Combine into varianceCoverage = E[Y^2] - E[Y]^2
  refine ⟨hmean_cov, ?_⟩
  have hvar_eq : varianceCoverage q length radius draws =
      uniformAverage (fun centers : Sample q length draws => (uncov centers : ℚ) ^ 2) -
        (uniformAverage (fun centers : Sample q length draws => (uncov centers : ℚ))) ^ 2 := by
    let μY : ℚ := uniformAverage (fun centers : Sample q length draws => (uncov centers : ℚ))
    have hdiff : ∀ centers : Sample q length draws,
        ((coveredSize radius centers : ℚ) - meanCoverage q length radius draws) ^ 2 =
          ((uncov centers : ℚ) - μY) ^ 2 := by
      intro centers
      have h1 := congr_arg (Nat.cast (R := ℚ)) (hcov_add_uncov centers)
      push_cast at h1
      have h2 : meanCoverage q length radius draws = (Nnat : ℚ) - μY := by
        rw [hmean_cov, show μY = (Nnat : ℚ) * (1 - (Vnat : ℚ) / (Nnat : ℚ)) ^ draws from hmean_uncov]
        ring
      have h3 : (coveredSize radius centers : ℚ) - meanCoverage q length radius draws =
          -((uncov centers : ℚ) - μY) := by linarith
      rw [h3, neg_sq]
    unfold varianceCoverage
    simp_rw [hdiff]
    have hcard_ne : (Fintype.card (Sample q length draws) : ℚ) ≠ 0 := by
      rw [hcard_sample]; exact Nat.cast_ne_zero.mpr (ne_of_gt (pow_pos hN_pos draws))
    unfold uniformAverage
    have hexp : ∀ centers : Sample q length draws,
        ((uncov centers : ℚ) - μY) ^ 2 =
          (uncov centers : ℚ) ^ 2 - 2 * μY * (uncov centers : ℚ) + μY ^ 2 := fun _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, add_div, sub_div, mul_div_assoc, mul_div_cancel_left₀ _ hcard_ne]
    have hμ : (∑ x : Sample q length draws, (uncov x : ℚ)) /
        (Fintype.card (Sample q length draws) : ℚ) = μY := rfl
    rw [hμ]
    ring
  rw [hvar_eq, hsec_uncov, hmean_uncov]
  ring
