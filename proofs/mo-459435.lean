import OMAStatements.S_mo_459435

open Finset OMA.S_mo_459435

private lemma sum_unitChip {n : ℕ} (v : V n) :
    (∑ z : V n, unitChip v z) = 1 := by
  unfold unitChip
  simp

private lemma flow_zero {n : ℕ} (O : Finset (V n × V n)) :
    flow O 0 = 0 := by
  unfold flow
  simp

private lemma flow_add {n : ℕ} (O : Finset (V n × V n)) (a b : C n) :
    flow O (a + b) = flow O a + flow O b := by
  unfold flow
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ext z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  ring

private lemma flow_sub {n : ℕ} (O : Finset (V n × V n)) (a b : C n) :
    flow O (a - b) = flow O a - flow O b := by
  unfold flow
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ext z
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma sum_flow {n : ℕ} (O : Finset (V n × V n)) (a : C n) :
    (∑ z : V n, flow O a z) = 0 := by
  unfold flow
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_unitChip, sum_unitChip]
  ring

private lemma sum_move {n : ℕ} (O : Finset (V n × V n)) (L : Finset (Finset (V n)))
    (v : V n) (r : Finset (V n) → V n) :
    (∑ z : V n, move O L v r z) = 0 := by
  unfold move
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_flow, zero_add]
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  by_cases hve : v ∈ e
  · simp only [if_pos hve, Pi.sub_apply, Finset.sum_sub_distrib, sum_unitChip, sub_self]
  · simp [hve]

private lemma energy_identity {n : ℕ} (O : Finset (V n × V n)) (a : C n) :
    (∑ z : V n, a z * flow O a z) = - ∑ e ∈ O, (a e.1 - a e.2) ^ 2 := by
  unfold flow
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have h1 : (∑ z : V n, a z * ((a e.1 - a e.2) * (unitChip e.2 z - unitChip e.1 z))) =
      (a e.1 - a e.2) * ((∑ z : V n, a z * unitChip e.2 z) - ∑ z : V n, a z * unitChip e.1 z) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [h1]
  have hpick : ∀ u : V n, (∑ z : V n, a z * unitChip u z) = a u := by
    intro u
    unfold unitChip
    simp
  rw [hpick e.2, hpick e.1]
  ring

private lemma flow_eq_zero_of_disjoint_support {n : ℕ} (O : Finset (V n × V n))
    (W : Set (V n)) (a : C n)
    (ha : ∀ v ∈ W, a v = 0)
    (hf : ∀ u, u ∉ W → flow O a u = 0) :
    flow O a = 0 := by
  have hzero : (∑ z : V n, a z * flow O a z) = 0 := by
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : z ∈ W
    · simp [ha z hz]
    · simp [hf z hz]
  rw [energy_identity] at hzero
  have hsum : (∑ e ∈ O, (a e.1 - a e.2) ^ 2) = 0 := by linarith
  have hsq : ∀ e ∈ O, (a e.1 - a e.2) ^ 2 = 0 := by
    intro e he
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)).mp hsum e he
  unfold flow
  apply Finset.sum_eq_zero
  intro e he
  have hdiff : a e.1 - a e.2 = 0 := sq_eq_zero_iff.mp (hsq e he)
  simp [hdiff]

private lemma not_both_in_B {n : ℕ} (O : Finset (V n × V n)) (W : Set (V n))
    {x₁ x₂ : C n} {u₁ u₂ : V n} (hu₁ : u₁ ∈ W) (hu₂ : u₂ ∈ W) (hne : u₁ ≠ u₂)
    (hdiff : x₁ - x₂ = unitChip u₁ - unitChip u₂)
    (h1 : ∃ a : C n, (∀ v ∈ W, a v = 0) ∧ x₁ = flow O a)
    (h2 : ∃ a : C n, (∀ v ∈ W, a v = 0) ∧ x₂ = flow O a) : False := by
  obtain ⟨a₁, ha₁, rfl⟩ := h1
  obtain ⟨a₂, ha₂, rfl⟩ := h2
  have hf : flow O (a₁ - a₂) = unitChip u₁ - unitChip u₂ := by
    rw [flow_sub, hdiff]
  have hzero : flow O (a₁ - a₂) = 0 := by
    apply flow_eq_zero_of_disjoint_support O W (a₁ - a₂)
    · intro v hv
      simp [ha₁ v hv, ha₂ v hv]
    · intro u hu
      rw [hf]
      have hne1 : u ≠ u₁ := fun h => hu (h ▸ hu₁)
      have hne2 : u ≠ u₂ := fun h => hu (h ▸ hu₂)
      simp [unitChip, hne1, hne2]
  rw [hzero] at hf
  have hval := congrFun hf u₁
  simp [unitChip, hne] at hval

private lemma exists_two_valid_moves {n : ℕ} (O : Finset (V n × V n)) (L : Finset (Finset (V n)))
    (hL : ∀ e ∈ L, 3 ≤ e.card) {e₀ : Finset (V n)} (he₀ : e₀ ∈ L) {v : V n} (hv : v ∈ e₀) :
    ∃ (u₁ u₂ : V n) (r₁ r₂ : Finset (V n) → V n),
      u₁ ∈ e₀ ∧ u₂ ∈ e₀ ∧ u₁ ≠ u₂ ∧
      Valid L v r₁ ∧ Valid L v r₂ ∧
      move O L v r₁ - move O L v r₂ = unitChip u₁ - unitChip u₂ := by
  classical
  have hcard : 2 ≤ (e₀.erase v).card := by
    have h3 := hL e₀ he₀
    rw [Finset.card_erase_of_mem hv]
    omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (e₀.erase v).card)
  have hu₁_mem : u₁ ∈ e₀ := Finset.mem_of_mem_erase hu₁
  have hu₁_ne : u₁ ≠ v := Finset.ne_of_mem_erase hu₁
  have hu₂_mem : u₂ ∈ e₀ := Finset.mem_of_mem_erase hu₂
  have hu₂_ne : u₂ ≠ v := Finset.ne_of_mem_erase hu₂
  have hex : ∀ e : Finset (V n), e ∈ L → v ∈ e → ∃ w ∈ e, w ≠ v := by
    intro e he hve
    have hc : 0 < (e.erase v).card := by
      have := hL e he
      rw [Finset.card_erase_of_mem hve]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hc
    exact ⟨w, Finset.mem_of_mem_erase hw, Finset.ne_of_mem_erase hw⟩
  let base : Finset (V n) → V n := fun e =>
    if h : e ∈ L ∧ v ∈ e then (hex e h.1 h.2).choose else v
  let r₁ : Finset (V n) → V n := fun e => if e = e₀ then u₁ else base e
  let r₂ : Finset (V n) → V n := fun e => if e = e₀ then u₂ else base e
  have hr₁ : Valid L v r₁ := by
    intro e he hve
    by_cases heq : e = e₀
    · subst heq; simp [r₁, hu₁_mem, hu₁_ne]
    · change (if e = e₀ then u₁ else base e) ∈ e ∧ (if e = e₀ then u₁ else base e) ≠ v
      rw [if_neg heq]
      dsimp only [base]
      rw [dif_pos ⟨he, hve⟩]
      exact (hex e he hve).choose_spec
  have hr₂ : Valid L v r₂ := by
    intro e he hve
    by_cases heq : e = e₀
    · subst heq; simp [r₂, hu₂_mem, hu₂_ne]
    · change (if e = e₀ then u₂ else base e) ∈ e ∧ (if e = e₀ then u₂ else base e) ≠ v
      rw [if_neg heq]
      dsimp only [base]
      rw [dif_pos ⟨he, hve⟩]
      exact (hex e he hve).choose_spec
  refine ⟨u₁, u₂, r₁, r₂, hu₁_mem, hu₂_mem, hne, hr₁, hr₂, ?_⟩
  unfold move
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single e₀]
  · simp only [hv, if_true, r₁, r₂]
    abel
  · intro e _ hne_e
    by_cases hve : v ∈ e
    · simp [hve, r₁, r₂, hne_e]
    · simp [hve]
  · intro hnot; exact absurd he₀ hnot

private lemma not_force_of_bad {n : ℕ} (O : Finset (V n × V n)) (L : Finset (Finset (V n)))
    (hL : ∀ e ∈ L, 3 ≤ e.card) :
    ∀ c : C n, Force O L c →
      (∑ z : V n, c z) = 0 →
      (¬ ∃ a : C n, (∀ v, (∃ e ∈ L, v ∈ e) → a v = 0) ∧ c = flow O a) →
      False := by
  intro c hF
  induction hF with
  | stop c hnonneg =>
    intro hsum hnotB
    have hc0 : c = 0 := by
      ext z
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hnonneg w)).mp hsum z (Finset.mem_univ z)
    apply hnotB
    refine ⟨0, by simp, ?_⟩
    rw [hc0, flow_zero]
  | step c v hstep ih =>
    intro hsum hnotB
    let W : Set (V n) := {w | ∃ e ∈ L, w ∈ e}
    by_cases hv : v ∈ W
    · obtain ⟨e₀, he₀, hve₀⟩ := hv
      obtain ⟨u₁, u₂, r₁, r₂, hu₁, hu₂, hne, hr₁, hr₂, hmdiff⟩ :=
        exists_two_valid_moves O L hL he₀ hve₀
      have hsum1 : (∑ z : V n, (c + move O L v r₁) z) = 0 := by
        simp [Finset.sum_add_distrib, hsum, sum_move]
      have hsum2 : (∑ z : V n, (c + move O L v r₂) z) = 0 := by
        simp [Finset.sum_add_distrib, hsum, sum_move]
      by_cases h1 : ∃ a : C n, (∀ w ∈ W, a w = 0) ∧ c + move O L v r₁ = flow O a
      · apply ih r₂ hr₂ hsum2
        intro h2
        have hdiff : (c + move O L v r₁) - (c + move O L v r₂) = unitChip u₁ - unitChip u₂ := by
          rw [add_sub_add_left_eq_sub, hmdiff]
        exact not_both_in_B O W ⟨e₀, he₀, hu₁⟩ ⟨e₀, he₀, hu₂⟩ hne hdiff h1 h2
      · exact ih r₁ hr₁ hsum1 h1
    · let r : Finset (V n) → V n := fun _ => v
      have hr : Valid L v r := by
        intro e he hve
        exact absurd ⟨e, he, hve⟩ hv
      have hmove : move O L v r = flow O (unitChip v) := by
        unfold move
        have hzero : (∑ e ∈ L, if v ∈ e then unitChip (r e) - unitChip v else (0 : C n)) = 0 := by
          apply Finset.sum_eq_zero
          intro e he
          have hnot : v ∉ e := fun hve => hv ⟨e, he, hve⟩
          simp [hnot]
        rw [hzero, add_zero]
      have hsum' : (∑ z : V n, (c + move O L v r) z) = 0 := by
        simp [Finset.sum_add_distrib, hsum, sum_move]
      apply ih r hr hsum'
      intro ⟨a, ha, hEq⟩
      apply hnotB
      refine ⟨a - unitChip v, ?_, ?_⟩
      · intro w hw
        have hne : w ≠ v := fun h => hv (h ▸ hw)
        simp [ha w hw, unitChip, hne]
      · rw [flow_sub, ← hEq, hmove]
        abel

private lemma solo_implies_force_empty {n : ℕ} (O : Finset (V n × V n)) {c : C n}
    (hS : Solo O ∅ c) : Force O ∅ c := by
  induction hS with
  | stop c h => exact Force.stop c h
  | step c v r _ _ ih =>
    apply Force.step c v
    intro r' _
    have hm : move O ∅ v r' = move O ∅ v r := by
      unfold move; simp
    rw [hm]
    exact ih

theorem OMA.solution : type_of% @OMA.S_mo_459435.main := by
  intro n O L _ hL
  constructor
  · rintro ⟨c, hS, hnotF⟩
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact hnotF (solo_implies_force_empty O hS)
  · intro hne
    obtain ⟨e₀, he₀⟩ := hne
    have hcard : 0 < e₀.card := by have := hL e₀ he₀; omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hcard
    obtain ⟨u₁, u₂, r₁, r₂, hu₁, hu₂, hne_u, hr₁, hr₂, hmdiff⟩ :=
      exists_two_valid_moves O L hL he₀ hv₀
    let c₁ : C n := - move O L v₀ r₁
    let c₂ : C n := - move O L v₀ r₂
    have hS1 : Solo O L c₁ := by
      refine Solo.step c₁ v₀ r₁ hr₁ ?_
      have h0 : c₁ + move O L v₀ r₁ = 0 := by simp [c₁]
      rw [h0]
      exact Solo.stop 0 (fun _ => le_refl 0)
    have hS2 : Solo O L c₂ := by
      refine Solo.step c₂ v₀ r₂ hr₂ ?_
      have h0 : c₂ + move O L v₀ r₂ = 0 := by simp [c₂]
      rw [h0]
      exact Solo.stop 0 (fun _ => le_refl 0)
    have hsum1 : (∑ z : V n, c₁ z) = 0 := by
      simp [c₁, Finset.sum_neg_distrib, sum_move]
    have hsum2 : (∑ z : V n, c₂ z) = 0 := by
      simp [c₂, Finset.sum_neg_distrib, sum_move]
    let W : Set (V n) := {w | ∃ e ∈ L, w ∈ e}
    by_cases h1 : ∃ a : C n, (∀ w ∈ W, a w = 0) ∧ c₁ = flow O a
    · refine ⟨c₂, hS2, fun hF2 => not_force_of_bad O L hL c₂ hF2 hsum2 ?_⟩
      intro h2
      have hdiff : c₂ - c₁ = unitChip u₁ - unitChip u₂ := by
        simp only [c₁, c₂]
        rw [← hmdiff]
        abel
      exact not_both_in_B O W ⟨e₀, he₀, hu₁⟩ ⟨e₀, he₀, hu₂⟩ hne_u hdiff h2 h1
    · exact ⟨c₁, hS1, fun hF1 => not_force_of_bad O L hL c₁ hF1 hsum1 h1⟩
