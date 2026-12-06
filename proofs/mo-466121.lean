import OMAStatements.S_mo_466121

namespace OMA.P_mo_466121

open Classical in
private noncomputable def diagStep (a : ℕ → ℕ → Bool) : ℕ → Σ' (S : Set ℕ), S.Infinite
  | 0 => ⟨Set.univ, Set.infinite_univ⟩
  | m + 1 =>
    let S := (diagStep a m).1
    let hS := (diagStep a m).2
    if h : (S ∩ {i | a i m = true}).Infinite then
      ⟨S ∩ {i | a i m = true}, h⟩
    else
      ⟨S ∩ {i | a i m = false}, by
        have huni : S = (S ∩ {i | a i m = true}) ∪ (S ∩ {i | a i m = false}) := by
          ext i
          by_cases haim : a i m = true
          · simp [haim]
          · simp [haim]
        have hS' : S.Infinite := hS
        rw [huni, Set.infinite_union] at hS'
        exact hS'.resolve_left h⟩

private lemma diag_subseq (a : ℕ → ℕ → Bool) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, ∃ b : Bool, ∀ j : ℕ, m ≤ j → a (φ j) m = b := by
  classical
  have hsub : ∀ m, (diagStep a (m + 1)).1 ⊆ (diagStep a m).1 := by
    intro m i hi
    dsimp only [diagStep] at hi
    split_ifs at hi
    · exact hi.1
    · exact hi.1
  have hconst : ∀ m, ∃ b : Bool, ∀ i ∈ (diagStep a (m + 1)).1, a i m = b := by
    intro m
    dsimp only [diagStep]
    split_ifs
    · refine ⟨true, fun i hi => hi.2⟩
    · refine ⟨false, fun i hi => hi.2⟩
  have hchain : ∀ m j, m ≤ j → (diagStep a j).1 ⊆ (diagStep a m).1 := by
    intro m j hmj
    induction hmj with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact (hsub _).trans ih
  let φ : ℕ → ℕ := fun n =>
    Nat.rec (Classical.choose (diagStep a 1).2.nonempty)
      (fun k prev => Classical.choose ((diagStep a (k + 2)).2.exists_gt prev)) n
  have hmem : ∀ n, φ n ∈ (diagStep a (n + 1)).1 := by
    intro n
    cases n with
    | zero => exact Classical.choose_spec (diagStep a 1).2.nonempty
    | succ k => exact (Classical.choose_spec ((diagStep a (k + 2)).2.exists_gt (φ k))).1
  have hstep_lt : ∀ n, φ n < φ (n + 1) := by
    intro n
    exact (Classical.choose_spec ((diagStep a (n + 2)).2.exists_gt (φ n))).2
  refine ⟨φ, strictMono_nat_of_lt_succ hstep_lt, fun m => ?_⟩
  rcases hconst m with ⟨b, hb⟩
  refine ⟨b, fun j hmj => ?_⟩
  exact hb (φ j) (hchain (m + 1) (j + 1) (Nat.succ_le_succ hmj) (hmem j))

private lemma freeGroup_countable (k : ℕ) : Countable (FreeGroup (Fin k)) := by
  refine Function.Injective.countable (f := FreeGroup.toWord (α := Fin k)) fun u v huv => ?_
  rw [← FreeGroup.mk_toWord (x := u), ← FreeGroup.mk_toWord (x := v), huv]

private lemma freeGroup_ball_finite (k R : ℕ) :
    ({w : FreeGroup (Fin k) | w.norm ≤ R}).Finite := by
  let emb : {w : FreeGroup (Fin k) | w.norm ≤ R} → (Fin R → Option (Fin k × Bool)) :=
    fun w i => w.1.toWord[i]?
  refine Finite.of_injective emb fun w₁ w₂ h => ?_
  have hlen₁ : w₁.1.toWord.length ≤ R := w₁.2
  have hlen₂ : w₂.1.toWord.length ≤ R := w₂.2
  have hlist : w₁.1.toWord = w₂.1.toWord := by
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < R
    · exact congr_fun h ⟨i, hi⟩
    · have hi' : R ≤ i := le_of_not_gt hi
      rw [List.getElem?_eq_none (hlen₁.trans hi'), List.getElem?_eq_none (hlen₂.trans hi')]
  ext
  rw [← FreeGroup.mk_toWord (x := w₁.1), ← FreeGroup.mk_toWord (x := w₂.1), hlist]

private lemma norm_one_fg (k : ℕ) : (1 : FreeGroup (Fin k)).norm = 0 := by
  simp [FreeGroup.norm]

private lemma norm_eq_zero_fg {k : ℕ} {w : FreeGroup (Fin k)} (hw : w.norm = 0) : w = 1 := by
  have hlen : w.toWord.length = 0 := hw
  have hnil : w.toWord = [] := List.eq_nil_of_length_eq_zero hlen
  rw [← FreeGroup.mk_toWord (x := w), hnil]
  rfl

private lemma norm_inv_fg {k : ℕ} (w : FreeGroup (Fin k)) : w⁻¹.norm = w.norm :=
  FreeGroup.norm_inv_eq

private lemma norm_mul_le_fg {k : ℕ} (u v : FreeGroup (Fin k)) :
    (u * v).norm ≤ u.norm + v.norm :=
  FreeGroup.norm_mul_le u v

private lemma lift_surjective {G : Type} [Group G] {k : ℕ} {s : Fin k → G}
    (hs : Subgroup.closure (Set.range s) = ⊤) :
    Function.Surjective (FreeGroup.lift s) := by
  intro g
  have hg : g ∈ Subgroup.closure (Set.range s) := hs ▸ Subgroup.mem_top g
  have hle : Subgroup.closure (Set.range s) ≤ (FreeGroup.lift s).range := by
    rw [Subgroup.closure_le]
    rintro x ⟨a, rfl⟩
    exact ⟨FreeGroup.of a, by simp⟩
  exact hle hg

private lemma exists_word_wordNorm {G : Type} [Group G] {k : ℕ} {s : Fin k → G}
    (hs : Subgroup.closure (Set.range s) = ⊤) (g : G) :
    ∃ w : FreeGroup (Fin k), FreeGroup.lift s w = g ∧ w.norm = OMA.S_mo_466121.wordNorm s g := by
  obtain ⟨w0, hw0⟩ := lift_surjective hs g
  have hne : {n | ∃ w : FreeGroup (Fin k), FreeGroup.lift s w = g ∧ w.norm = n}.Nonempty :=
    ⟨w0.norm, w0, hw0, rfl⟩
  exact Nat.sInf_mem hne

private lemma wordNorm_le_of_lift {G : Type} [Group G] {k : ℕ} (s : Fin k → G)
    {w : FreeGroup (Fin k)} {g : G} (hw : FreeGroup.lift s w = g) :
    OMA.S_mo_466121.wordNorm s g ≤ w.norm :=
  Nat.sInf_le ⟨w, hw, rfl⟩

private lemma wordNorm_one {G : Type} [Group G] {k : ℕ} (s : Fin k → G) :
    OMA.S_mo_466121.wordNorm s 1 = 0 :=
  Nat.eq_zero_of_le_zero ((wordNorm_le_of_lift s (map_one _)).trans_eq (norm_one_fg k))

private lemma ball_zero_eq_singleton {G : Type} [Group G] {k : ℕ} {s : Fin k → G}
    (hs : Subgroup.closure (Set.range s) = ⊤) :
    OMA.S_mo_466121.ball s 0 = {1} := by
  ext g
  simp only [OMA.S_mo_466121.ball, Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.le_zero]
  constructor
  · intro hg
    obtain ⟨w, rfl, hwn⟩ := exists_word_wordNorm hs g
    rw [hg] at hwn
    rw [norm_eq_zero_fg hwn, map_one]
  · rintro rfl
    exact wordNorm_one s

end OMA.P_mo_466121

/-- Gromov's compactness theorem for marked `k`-generated groups via diagonalization on `FreeGroup (Fin k)`. -/
theorem OMA.solution : type_of% @OMA.S_mo_466121.main := by
  classical
  intro k Γ _ s hs
  obtain ⟨inj, hinj⟩ := OMA.P_mo_466121.freeGroup_countable k
  let enum : ℕ → FreeGroup (Fin k) := fun n =>
    if h : ∃ w : FreeGroup (Fin k), inj w = n then Classical.choose h else 1
  have henum : Function.Surjective enum := fun w => by
    refine ⟨inj w, ?_⟩
    dsimp only [enum]
    rw [dif_pos ⟨w, rfl⟩]
    exact hinj (Classical.choose_spec (⟨w, rfl⟩ : ∃ u : FreeGroup (Fin k), inj u = inj w))
  let π : ∀ i, FreeGroup (Fin k) →* Γ i := fun i => FreeGroup.lift (s i)
  let a : ℕ → ℕ → Bool := fun i m => decide (π i (enum m) = 1)
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := OMA.P_mo_466121.diag_subseq a
  have hstab : ∀ w : FreeGroup (Fin k),
      (∃ M : ℕ, ∀ j, M ≤ j → π (φ j) w = 1) ∨
      (∃ M : ℕ, ∀ j, M ≤ j → π (φ j) w ≠ 1) := by
    intro w
    obtain ⟨m, rfl⟩ := henum w
    rcases hφ_lim m with ⟨b, hb⟩
    cases b
    · right
      refine ⟨m, fun j hj => ?_⟩
      have hdec := hb j hj
      change decide (π (φ j) (enum m) = 1) = false at hdec
      simpa using hdec
    · left
      refine ⟨m, fun j hj => ?_⟩
      have hdec := hb j hj
      change decide (π (φ j) (enum m) = 1) = true at hdec
      simpa using hdec
  let N : Subgroup (FreeGroup (Fin k)) :=
    { carrier := {w | ∃ M : ℕ, ∀ j, M ≤ j → π (φ j) w = 1}
      one_mem' := ⟨0, fun _ _ => map_one _⟩
      mul_mem' := by
        rintro u v ⟨M₁, h₁⟩ ⟨M₂, h₂⟩
        refine ⟨max M₁ M₂, fun j hj => ?_⟩
        rw [map_mul, h₁ j (le_trans (le_max_left _ _) hj), h₂ j (le_trans (le_max_right _ _) hj),
          mul_one]
      inv_mem' := by
        rintro u ⟨M, h⟩
        refine ⟨M, fun j hj => ?_⟩
        rw [map_inv, h j hj, inv_one] }
  have hN_normal : N.Normal :=
    { conj_mem := by
        rintro w ⟨M, hw⟩ u
        refine ⟨M, fun j hj => ?_⟩
        simp only [map_mul, map_inv, hw j hj, mul_one, mul_inv_cancel] }
  let Δ := FreeGroup (Fin k) ⧸ N
  let t : Fin k → Δ := fun i => QuotientGroup.mk (FreeGroup.of i)
  have hΔ_gen : Subgroup.closure (Set.range t) = ⊤ := by
    rw [eq_top_iff]
    intro δ _
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective δ
    have hmem : ∀ x : FreeGroup (Fin k),
        (QuotientGroup.mk x : Δ) ∈ Subgroup.closure (Set.range t) := by
      intro x
      induction x using FreeGroup.induction_on with
      | C1 => exact (Subgroup.closure (Set.range t)).one_mem
      | of a => exact Subgroup.subset_closure ⟨a, rfl⟩
      | inv_of a =>
        rw [QuotientGroup.mk_inv]
        exact (Subgroup.closure (Set.range t)).inv_mem (Subgroup.subset_closure ⟨a, rfl⟩)
      | mul u v hu hv =>
        rw [QuotientGroup.mk_mul]
        exact (Subgroup.closure (Set.range t)).mul_mem hu hv
    exact hmem w
  have h_lift_t : ∀ w : FreeGroup (Fin k), FreeGroup.lift t w = (QuotientGroup.mk w : Δ) := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => rfl
    | of a => simp [t]
    | inv_of a => simp [t]
    | mul u v hu hv => simp [map_mul, hu, hv]
  have hagree : ∀ R : ℕ, ∃ J : ℕ, ∀ j, J ≤ j →
      ∀ w : FreeGroup (Fin k), w.norm ≤ R → (π (φ j) w = 1 ↔ w ∈ N) := by
    intro R
    have hfin : ({w : FreeGroup (Fin k) | w.norm ≤ R}).Finite :=
      OMA.P_mo_466121.freeGroup_ball_finite k R
    let S := hfin.toFinset
    have hchoose : ∀ w : FreeGroup (Fin k),
        ∃ M : ℕ, ∀ j, M ≤ j → (π (φ j) w = 1 ↔ w ∈ N) := by
      intro w
      rcases hstab w with ⟨M, hM⟩ | ⟨M, hM⟩
      · refine ⟨M, fun j hj => ?_⟩
        exact ⟨fun _ => ⟨M, hM⟩, fun _ => hM j hj⟩
      · refine ⟨M, fun j hj => ?_⟩
        refine ⟨fun h1 => absurd h1 (hM j hj), ?_⟩
        rintro ⟨M', hM'⟩
        exact absurd (hM' (max M M') (le_max_right _ _)) (hM (max M M') (le_max_left _ _))
    choose Mf hMf using hchoose
    refine ⟨S.sup Mf, fun j hj w hw => ?_⟩
    have hwS : w ∈ S := hfin.mem_toFinset.mpr hw
    exact hMf w j (le_trans (Finset.le_sup hwS) hj)
  let Jfun : ℕ → ℕ := fun m =>
    Nat.rec 0 (fun r prev => max (prev + 1) (Classical.choose (hagree (2 * (r + 1))))) m
  have hJ_zero : Jfun 0 = 0 := rfl
  have hJ_mono : StrictMono Jfun := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    change Jfun n < max (Jfun n + 1) _
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hJ_spec : ∀ r, 0 < r → ∀ j, Jfun r ≤ j →
      ∀ w : FreeGroup (Fin k), w.norm ≤ 2 * r → (π (φ j) w = 1 ↔ w ∈ N) := by
    intro r hr
    cases r with
    | zero => exact absurd hr (lt_irrefl 0)
    | succ r =>
      intro j hj w hw
      have hj' : Classical.choose (hagree (2 * (r + 1))) ≤ j :=
        le_trans (le_max_right _ _) hj
      exact Classical.choose_spec (hagree (2 * (r + 1))) j hj' w hw
  let r : ℕ → ℕ := fun j =>
    Nat.rec 0 (fun n prev => if Jfun (prev + 1) ≤ n + 1 then prev + 1 else prev) j
  have hr_le : ∀ j, Jfun (r j) ≤ j := by
    intro j
    induction j with
    | zero => simp [r, hJ_zero]
    | succ n ih =>
      change Jfun (if Jfun (r n + 1) ≤ n + 1 then r n + 1 else r n) ≤ n + 1
      split_ifs with h
      · exact h
      · exact le_trans ih (Nat.le_succ n)
  have hr_le_succ : ∀ j, r j ≤ r (j + 1) := by
    intro j
    change r j ≤ if Jfun (r j + 1) ≤ j + 1 then r j + 1 else r j
    split_ifs
    · exact Nat.le_succ _
    · exact le_rfl
  have hr_mono : Monotone r := monotone_nat_of_le_succ hr_le_succ
  have hr_ge : ∀ M j, Jfun M ≤ j → M ≤ r j := by
    intro M
    induction M with
    | zero => intro j _; exact Nat.zero_le _
    | succ M ih =>
      intro j hj
      have hlt : Jfun M < j := lt_of_lt_of_le (hJ_mono (Nat.lt_succ_self M)) hj
      cases j with
      | zero => exact absurd hlt (Nat.not_lt_zero _)
      | succ n =>
        have hMn : M ≤ r n := ih n (Nat.lt_succ_iff.mp hlt)
        change M + 1 ≤ if Jfun (r n + 1) ≤ n + 1 then r n + 1 else r n
        rcases eq_or_lt_of_le hMn with hEq | hLt
        · rw [← hEq, if_pos hj]
        · split_ifs
          · exact le_trans hLt (Nat.le_succ _)
          · exact hLt
  have hr_tendsto : Filter.Tendsto r Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    exact ⟨Jfun M, fun j hj => hr_ge M j hj⟩
  refine ⟨φ, hφ_mono, Δ, inferInstance, t, hΔ_gen, r, hr_tendsto, fun j => ?_⟩
  rcases Nat.eq_zero_or_pos (r j) with hr0 | hr_pos
  · refine ⟨fun _ => 1, ?_, ?_⟩
    · rw [hr0, OMA.P_mo_466121.ball_zero_eq_singleton hΔ_gen,
        OMA.P_mo_466121.ball_zero_eq_singleton (hs (φ j))]
      refine ⟨fun _ _ => rfl, fun _ hx _ hy _ => by rw [hx, hy], fun _ hy => ⟨1, rfl, hy.symm⟩⟩
    · intro δ₁ δ₂ hsum
      rw [hr0, Nat.le_zero, Nat.add_eq_zero_iff] at hsum
      have h1 : δ₁ ∈ OMA.S_mo_466121.ball t 0 := hsum.1.le
      have h2 : δ₂ ∈ OMA.S_mo_466121.ball t 0 := hsum.2.le
      rw [OMA.P_mo_466121.ball_zero_eq_singleton hΔ_gen] at h1 h2
      rw [h1, h2]
      simp
  · have hag := hJ_spec (r j) hr_pos j (hr_le j)
    let wOf : Δ → FreeGroup (Fin k) := fun δ =>
      Classical.choose (OMA.P_mo_466121.exists_word_wordNorm hΔ_gen δ)
    have hwOf_lift : ∀ δ, (QuotientGroup.mk (wOf δ) : Δ) = δ := fun δ => by
      rw [← h_lift_t (wOf δ)]
      exact (Classical.choose_spec (OMA.P_mo_466121.exists_word_wordNorm hΔ_gen δ)).1
    have hwOf_norm : ∀ δ, (wOf δ).norm = OMA.S_mo_466121.wordNorm t δ := fun δ =>
      (Classical.choose_spec (OMA.P_mo_466121.exists_word_wordNorm hΔ_gen δ)).2
    let f : Δ → Γ (φ j) := fun δ => π (φ j) (wOf δ)
    refine ⟨f, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro δ hδ
        change OMA.S_mo_466121.wordNorm (s (φ j)) (π (φ j) (wOf δ)) ≤ r j
        refine le_trans (OMA.P_mo_466121.wordNorm_le_of_lift (s (φ j)) rfl) ?_
        rw [hwOf_norm]
        exact hδ
      · intro δ₁ hδ₁ δ₂ hδ₂ heq
        have h1 : π (φ j) (wOf δ₁ * (wOf δ₂)⁻¹) = 1 := by
          rw [map_mul, map_inv]
          exact mul_inv_eq_one.mpr heq
        have hn : (wOf δ₁ * (wOf δ₂)⁻¹).norm ≤ 2 * r j := by
          calc
            (wOf δ₁ * (wOf δ₂)⁻¹).norm
              ≤ (wOf δ₁).norm + (wOf δ₂)⁻¹.norm := OMA.P_mo_466121.norm_mul_le_fg _ _
            _ = (wOf δ₁).norm + (wOf δ₂).norm := by rw [OMA.P_mo_466121.norm_inv_fg]
            _ = OMA.S_mo_466121.wordNorm t δ₁ + OMA.S_mo_466121.wordNorm t δ₂ := by
              rw [hwOf_norm, hwOf_norm]
            _ ≤ r j + r j := Nat.add_le_add hδ₁ hδ₂
            _ = 2 * r j := by ring
        have hNmem : wOf δ₁ * (wOf δ₂)⁻¹ ∈ N := (hag _ hn).mp h1
        have hq : (QuotientGroup.mk (wOf δ₁) : Δ) = QuotientGroup.mk (wOf δ₂) := by
          rw [QuotientGroup.eq]
          have hconj : (wOf δ₁)⁻¹ * (wOf δ₁ * (wOf δ₂)⁻¹)⁻¹ * ((wOf δ₁)⁻¹)⁻¹ ∈ N :=
            hN_normal.conj_mem _ (N.inv_mem hNmem) (wOf δ₁)⁻¹
          simpa [mul_assoc] using hconj
        rw [hwOf_lift, hwOf_lift] at hq
        exact hq
      · intro g hg
        obtain ⟨w, hwg, hwn⟩ := OMA.P_mo_466121.exists_word_wordNorm (hs (φ j)) g
        let δ : Δ := QuotientGroup.mk w
        have hδ_ball : δ ∈ OMA.S_mo_466121.ball t (r j) := by
          change OMA.S_mo_466121.wordNorm t δ ≤ r j
          refine le_trans (OMA.P_mo_466121.wordNorm_le_of_lift t (h_lift_t w)) ?_
          rw [hwn]
          exact hg
        have hNmem : wOf δ * w⁻¹ ∈ N := by
          have hq : (QuotientGroup.mk (wOf δ) : Δ) = QuotientGroup.mk w := by rw [hwOf_lift]
          rw [QuotientGroup.eq] at hq
          have hconj : wOf δ * ((wOf δ)⁻¹ * w)⁻¹ * (wOf δ)⁻¹ ∈ N :=
            hN_normal.conj_mem _ (N.inv_mem hq) (wOf δ)
          simpa [mul_assoc] using hconj
        have hn : (wOf δ * w⁻¹).norm ≤ 2 * r j := by
          calc
            (wOf δ * w⁻¹).norm ≤ (wOf δ).norm + w⁻¹.norm := OMA.P_mo_466121.norm_mul_le_fg _ _
            _ = (wOf δ).norm + w.norm := by rw [OMA.P_mo_466121.norm_inv_fg]
            _ = OMA.S_mo_466121.wordNorm t δ + OMA.S_mo_466121.wordNorm (s (φ j)) g := by
              rw [hwOf_norm, hwn]
            _ ≤ r j + r j := Nat.add_le_add hδ_ball hg
            _ = 2 * r j := by ring
        have hpi : π (φ j) (wOf δ * w⁻¹) = 1 := (hag _ hn).mpr hNmem
        refine ⟨δ, hδ_ball, ?_⟩
        change π (φ j) (wOf δ) = g
        rw [map_mul, map_inv] at hpi
        rw [mul_inv_eq_one.mp hpi]
        exact hwg
    · intro δ₁ δ₂ hsum
      let δ₃ := δ₁ * δ₂⁻¹
      have h3_lift : FreeGroup.lift t (wOf δ₁ * (wOf δ₂)⁻¹) = δ₃ := by
        rw [map_mul, map_inv, h_lift_t, h_lift_t, hwOf_lift, hwOf_lift]
      have h3_norm : OMA.S_mo_466121.wordNorm t δ₃ ≤ r j := by
        refine le_trans (OMA.P_mo_466121.wordNorm_le_of_lift t h3_lift) ?_
        calc
          (wOf δ₁ * (wOf δ₂)⁻¹).norm
            ≤ (wOf δ₁).norm + (wOf δ₂)⁻¹.norm := OMA.P_mo_466121.norm_mul_le_fg _ _
          _ = OMA.S_mo_466121.wordNorm t δ₁ + OMA.S_mo_466121.wordNorm t δ₂ := by
            rw [OMA.P_mo_466121.norm_inv_fg, hwOf_norm, hwOf_norm]
          _ ≤ r j := hsum
      let u := wOf δ₃ * (wOf δ₁ * (wOf δ₂)⁻¹)⁻¹
      have hu_N : u ∈ N := by
        have hq : (QuotientGroup.mk (wOf δ₃) : Δ) = QuotientGroup.mk (wOf δ₁ * (wOf δ₂)⁻¹) := by
          rw [hwOf_lift, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hwOf_lift, hwOf_lift]
        rw [QuotientGroup.eq] at hq
        have hconj : wOf δ₃ * ((wOf δ₃)⁻¹ * (wOf δ₁ * (wOf δ₂)⁻¹))⁻¹ * (wOf δ₃)⁻¹ ∈ N :=
          hN_normal.conj_mem _ (N.inv_mem hq) (wOf δ₃)
        simpa [u, mul_assoc] using hconj
      have hu_norm : u.norm ≤ 2 * r j := by
        calc
          u.norm ≤ (wOf δ₃).norm + (wOf δ₁ * (wOf δ₂)⁻¹)⁻¹.norm :=
            OMA.P_mo_466121.norm_mul_le_fg _ _
          _ = (wOf δ₃).norm + (wOf δ₁ * (wOf δ₂)⁻¹).norm := by
            rw [OMA.P_mo_466121.norm_inv_fg]
          _ ≤ (wOf δ₃).norm + ((wOf δ₁).norm + (wOf δ₂)⁻¹.norm) :=
            Nat.add_le_add_left (OMA.P_mo_466121.norm_mul_le_fg _ _) _
          _ = OMA.S_mo_466121.wordNorm t δ₃ +
              (OMA.S_mo_466121.wordNorm t δ₁ + OMA.S_mo_466121.wordNorm t δ₂) := by
            rw [OMA.P_mo_466121.norm_inv_fg, hwOf_norm, hwOf_norm, hwOf_norm]
          _ ≤ r j + r j := Nat.add_le_add h3_norm hsum
          _ = 2 * r j := by ring
      have hpi : π (φ j) u = 1 := (hag u hu_norm).mpr hu_N
      change π (φ j) (wOf δ₃) = π (φ j) (wOf δ₁) * (π (φ j) (wOf δ₂))⁻¹
      simp only [u, map_mul, map_inv] at hpi
      exact mul_inv_eq_one.mp hpi
