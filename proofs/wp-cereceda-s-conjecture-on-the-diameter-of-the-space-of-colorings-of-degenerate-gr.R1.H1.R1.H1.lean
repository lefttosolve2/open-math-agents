import OMAReductions.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H1_R1

-- Proof of H1 (quadratic 4-coloring reconfiguration diameter for bipartite 2-degenerate graphs on Fin n)

section CerecedaBipartiteTwoDegenerate

open Classical
open OMA.S_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr
open OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H1_R1

private noncomputable def outN {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj (v i) (v j))

private lemma mem_outN {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n ≃ Fin n} {i j : Fin n} :
    j ∈ outN G v i ↔ i < j ∧ G.Adj (v i) (v j) := by
  simp [outN]

private lemma exists_peeling_order_two (n : ℕ) (G : SimpleGraph (Fin n)) (hdeg : IsDegenerate G 2) :
    ∃ v : Fin n ≃ Fin n, ∀ i : Fin n, (outN G v i).card ≤ 2 := by
  have haux : ∀ (m : ℕ) (S : Finset (Fin n)), S.card = m →
      ∃ f : Fin m → Fin n, (∀ i, f i ∈ S) ∧ Function.Injective f ∧
        ∀ i : Fin m, (Finset.univ.filter (fun j : Fin m => i < j ∧ G.Adj (f i) (f j))).card ≤ 2 := by
    intro m
    induction m with
    | zero =>
      intro S _
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro S hScard
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases hdeg S hSne with ⟨w, hwS, hw_deg⟩
      have hS'_card : (S.erase w).card = k := by
        rw [Finset.card_erase_of_mem hwS, hScard]
        simp
      rcases ih (S.erase w) hS'_card with ⟨f', hf'_mem, hf'_inj, hf'_deg⟩
      let f : Fin (k + 1) → Fin n := Fin.cons w f'
      have hf_mem : ∀ i, f i ∈ S :=
        Fin.cases hwS (fun p => Finset.mem_of_mem_erase (hf'_mem p))
      have hf_inj : Function.Injective f := by
        intro a b hab
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => rfl
          | succ q =>
            simp only [f, Fin.cons_zero, Fin.cons_succ] at hab
            exact absurd hab.symm (Finset.mem_erase.mp (hf'_mem q)).1
        | succ p =>
          cases b using Fin.cases with
          | zero =>
            simp only [f, Fin.cons_zero, Fin.cons_succ] at hab
            exact absurd hab (Finset.mem_erase.mp (hf'_mem p)).1
          | succ q =>
            simp only [f, Fin.cons_succ] at hab
            exact congrArg Fin.succ (hf'_inj hab)
      refine ⟨f, hf_mem, hf_inj, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero =>
        let J := Finset.univ.filter (fun j : Fin (k + 1) => (0 : Fin (k + 1)) < j ∧ G.Adj (f 0) (f j))
        let T := S.filter (fun u => G.Adj w u)
        have hJ_sub : J.image f ⊆ T := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨j, hjJ, rfl⟩
          have hj := (Finset.mem_filter.mp hjJ).2
          refine Finset.mem_filter.mpr ⟨hf_mem j, ?_⟩
          simpa [f] using hj.2
        have hT_set : (T : Set (Fin n)) = (S : Set (Fin n)) ∩ G.neighborSet w := by
          ext x
          simp [T, SimpleGraph.mem_neighborSet]
        have hT_card : T.card ≤ 2 := by
          have hnc : T.card = ((T : Set (Fin n))).ncard := (Set.ncard_coe_finset T).symm
          rw [hnc, hT_set]
          exact hw_deg
        calc J.card = (J.image f).card := (Finset.card_image_of_injective J hf_inj).symm
          _ ≤ T.card := Finset.card_le_card hJ_sub
          _ ≤ 2 := hT_card
      | succ i' =>
        let J := Finset.univ.filter (fun j : Fin (k + 1) => i'.succ < j ∧ G.Adj (f i'.succ) (f j))
        let J' := Finset.univ.filter (fun j' : Fin k => i' < j' ∧ G.Adj (f' i') (f' j'))
        have hJ_sub : J ⊆ J'.image Fin.succ := by
          intro j hj
          have hj_spec := (Finset.mem_filter.mp hj).2
          cases j using Fin.cases with
          | zero => exact absurd hj_spec.1 (by simp)
          | succ j' =>
            refine Finset.mem_image.mpr ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
            · exact Fin.succ_lt_succ_iff.mp hj_spec.1
            · simpa [f] using hj_spec.2
        calc J.card ≤ (J'.image Fin.succ).card := Finset.card_le_card hJ_sub
          _ ≤ J'.card := Finset.card_image_le
          _ ≤ 2 := hf'_deg i'
  rcases haux n Finset.univ (Finset.card_fin n) with ⟨f, _, hf_inj, hf_deg⟩
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  refine ⟨Equiv.ofBijective f hbij, fun i => ?_⟩
  have heq : outN G (Equiv.ofBijective f hbij) i =
      Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj (f i) (f j)) := rfl
  rw [heq]
  exact hf_deg i

private lemma upper_majorant_walk {n : ℕ} (G : SimpleGraph (Fin n))
    (c₁ c₂ : G.Coloring (Fin 4)) (hle : ∀ x : Fin n, c₁ x ≤ c₂ x) :
    ∃ p : (recoloringGraph G 4).Walk c₁ c₂,
      p.length ≤ (Finset.univ.filter (fun x : Fin n => c₁ x ≠ c₂ x)).card := by
  have haux : ∀ m : ℕ, ∀ c : G.Coloring (Fin 4),
      (∀ x : Fin n, c x ≤ c₂ x) →
      (Finset.univ.filter (fun x : Fin n => c x ≠ c₂ x)).card = m →
      ∃ p : (recoloringGraph G 4).Walk c c₂, p.length ≤ m := by
    intro m
    induction m with
    | zero =>
      intro c _ hm
      have hsub : Finset.univ.filter (fun x : Fin n => c x ≠ c₂ x) = ∅ :=
        Finset.card_eq_zero.mp hm
      have heq : c = c₂ := by
        apply RelHom.ext
        intro x
        by_contra hne
        have hmem : x ∈ Finset.univ.filter (fun y : Fin n => c y ≠ c₂ y) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩
        rw [hsub] at hmem
        exact Finset.notMem_empty x hmem
      subst heq
      exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
    | succ k ih =>
      intro c hcle hm
      let D := Finset.univ.filter (fun x : Fin n => c x ≠ c₂ x)
      have hDne : D.Nonempty := Finset.card_pos.mp (by change D.card > 0; rw [hm]; omega)
      rcases Finset.exists_max_image D c₂ hDne with ⟨x₀, hx₀D, hx₀_max⟩
      have hx₀_ne : c x₀ ≠ c₂ x₀ := (Finset.mem_filter.mp hx₀D).2
      let f' : Fin n → Fin 4 := fun x => if x = x₀ then c₂ x₀ else c x
      have hf'_valid : ∀ {x y : Fin n}, G.Adj x y → f' x ≠ f' y := by
        intro x y hadj
        by_cases hx : x = x₀
        · have hy : y ≠ x₀ := by
            intro hy0
            exact G.ne_of_adj hadj (hx.trans hy0.symm)
          dsimp only [f']
          rw [if_pos hx, if_neg hy]
          intro heq
          by_cases hy2 : c y = c₂ y
          · exact c₂.valid hadj (by rw [hx]; exact heq.trans hy2)
          · have hyD : y ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy2⟩
            have hmax := hx₀_max y hyD
            have hle_y := hcle y
            have heq2 : c y = c₂ y := le_antisymm hle_y (heq ▸ hmax)
            exact hy2 heq2
        · by_cases hy : y = x₀
          · dsimp only [f']
            rw [if_neg hx, if_pos hy]
            intro heq
            by_cases hx2 : c x = c₂ x
            · exact c₂.valid hadj (by rw [hy]; exact hx2.symm.trans heq)
            · have hxD : x ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx2⟩
              have hmax := hx₀_max x hxD
              have hle_x := hcle x
              have heq2 : c x = c₂ x := le_antisymm hle_x (heq.symm ▸ hmax)
              exact hx2 heq2
          · dsimp only [f']
            rw [if_neg hx, if_neg hy]
            exact c.valid hadj
      let c_mid : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk f' hf'_valid
      have hc_mid_apply : ∀ x : Fin n, c_mid x = if x = x₀ then c₂ x₀ else c x := fun _ => rfl
      have hadj_step : (recoloringGraph G 4).Adj c c_mid := by
        refine ⟨?_, Or.inl ⟨x₀, ?_, ?_⟩⟩
        · intro heq
          have h1 := congrArg (fun g => g x₀) heq
          rw [hc_mid_apply, if_pos rfl] at h1
          exact hx₀_ne h1
        · rw [hc_mid_apply, if_pos rfl]
          exact hx₀_ne
        · intro w hw
          rw [hc_mid_apply, if_neg hw]
      have hmid_le : ∀ x : Fin n, c_mid x ≤ c₂ x := by
        intro x
        rw [hc_mid_apply]
        split_ifs with hx
        · exact le_of_eq (congrArg c₂ hx.symm)
        · exact hcle x
      have hD_mid : Finset.univ.filter (fun x : Fin n => c_mid x ≠ c₂ x) = D.erase x₀ := by
        ext x
        rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter, hc_mid_apply]
        by_cases hx : x = x₀
        · subst hx
          simp
        · simp [hx]
      have hcard_mid : (Finset.univ.filter (fun x : Fin n => c_mid x ≠ c₂ x)).card = k := by
        rw [hD_mid, Finset.card_erase_of_mem hx₀D]
        rw [hm]
        simp
      rcases ih c_mid hmid_le hcard_mid with ⟨p_rest, hlen_rest⟩
      refine ⟨SimpleGraph.Walk.cons hadj_step p_rest, ?_⟩
      rw [SimpleGraph.Walk.length_cons]
      omega
  exact haux _ c₁ hle rfl

private def minColor (S : Finset (Fin 4)) : Fin 4 :=
  if h : S.Nonempty then S.min' h else 0

private lemma minColor_mem {S : Finset (Fin 4)} (h : S.Nonempty) : minColor S ∈ S := by
  dsimp only [minColor]
  rw [dif_pos h]
  exact Finset.min'_mem S h

private lemma minColor_le {S : Finset (Fin 4)} (h : S.Nonempty) {c : Fin 4} (hc : c ∈ S) :
    minColor S ≤ c := by
  dsimp only [minColor]
  rw [dif_pos h]
  exact Finset.min'_le S c hc

private lemma minColor_eq_zero_iff {S : Finset (Fin 4)} (h : S.Nonempty) :
    minColor S = 0 ↔ (0 : Fin 4) ∈ S := by
  constructor
  · intro heq
    rw [← heq]
    exact minColor_mem h
  · intro h0
    exact Fin.le_zero_iff.mp (minColor_le h h0)

private lemma minColor_le_two_of_two_le_card {S : Finset (Fin 4)} (hcard : 2 ≤ S.card) :
    minColor S ≤ 2 ∧ (minColor S = 2 → (3 : Fin 4) ∈ S) := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have h1lt : 1 < S.card := by omega
  rcases Finset.one_lt_card.mp h1lt with ⟨a, ha, b, hb, hab⟩
  have hex : ∃ d ∈ S, d ≠ minColor S := by
    by_cases ha_eq : a = minColor S
    · exact ⟨b, hb, fun h => hab (ha_eq.trans h.symm)⟩
    · exact ⟨a, ha, ha_eq⟩
  rcases hex with ⟨d, hdS, hd_ne⟩
  have hle_d : minColor S ≤ d := minColor_le hSne hdS
  have hlt_d : (minColor S).val < d.val :=
    lt_of_le_of_ne hle_d (fun h => hd_ne (Fin.ext h.symm))
  have hd_lt : d.val < 4 := d.isLt
  refine ⟨?_, ?_⟩
  · change (minColor S).val ≤ 2
    omega
  · intro hm2
    have hval2 : (minColor S).val = 2 := by rw [hm2]; rfl
    have hd3 : d = 3 := Fin.ext (by omega)
    rwa [← hd3]

private lemma fin4_le_two_cases (x : Fin 4) (hx : x ≤ 2) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exfalso
    revert hx
    decide

private lemma card_fin4_sdiff_ge {T : Finset (Fin 4)} (hT : T.card ≤ 2) :
    2 ≤ (Finset.univ \ T).card := by
  have hsub : (Finset.univ : Finset (Fin 4)) ⊆ (Finset.univ \ T) ∪ T := by
    intro x _
    by_cases hx : x ∈ T
    · exact Finset.mem_union_right _ hx
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
  have hle := Finset.card_le_card hsub
  have hun := Finset.card_union_le (Finset.univ \ T) T
  have huniv : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  omega

private lemma exists_mem_sdiff_of_card_lt {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : B.card < A.card) : (A \ B).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
  have hle := Finset.card_le_card hemp
  omega

private def buildRev (n : ℕ) (base : Fin n → Fin 4) (s : Fin n)
    (upd : Fin n → (Fin n → Fin 4) → Fin 4) : ℕ → (Fin n → Fin 4)
  | 0 => base
  | k + 1 =>
    let prev := buildRev n base s upd k
    fun i => if i.val + k + 1 = s.val then upd i prev else prev i

private lemma buildRev_stable (n : ℕ) (base : Fin n → Fin 4) (s : Fin n)
    (upd : Fin n → (Fin n → Fin 4) → Fin 4) :
    ∀ {k m : ℕ} {j : Fin n}, k ≤ m → s.val ≤ j.val + k →
      buildRev n base s upd m j = buildRev n base s upd k j := by
  intro k m j hkm hle
  induction m with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    rfl
  | succ m' ih =>
    by_cases hkm' : k = m' + 1
    · subst hkm'; rfl
    · have hk_le : k ≤ m' := by omega
      have hne : j.val + m' + 1 ≠ s.val := by omega
      dsimp only [buildRev]
      rw [if_neg hne]
      exact ih hk_le

private lemma buildRev_ge (n : ℕ) (base : Fin n → Fin 4) (s : Fin n)
    (upd : Fin n → (Fin n → Fin 4) → Fin 4) (m : ℕ) {j : Fin n} (hj : s ≤ j) :
    buildRev n base s upd m j = base j :=
  buildRev_stable n base s upd (Nat.zero_le m) (by have : s.val ≤ j.val := hj; omega)

private lemma buildRev_eq_upd (n : ℕ) (base : Fin n → Fin 4) (s : Fin n)
    (upd : Fin n → (Fin n → Fin 4) → Fin 4)
    (hdep : ∀ i f₁ f₂, (∀ j, i < j → f₁ j = f₂ j) → upd i f₁ = upd i f₂)
    {i : Fin n} (his : i < s) :
    buildRev n base s upd s.val i = upd i (buildRev n base s upd s.val) := by
  have hi_lt : i.val < s.val := his
  let k : ℕ := s.val - 1 - i.val
  have hk_le : k + 1 ≤ s.val := by omega
  have heq_s : i.val + k + 1 = s.val := by omega
  have h1 : buildRev n base s upd s.val i = buildRev n base s upd (k + 1) i :=
    buildRev_stable n base s upd hk_le (by omega)
  have h2 : buildRev n base s upd (k + 1) i = upd i (buildRev n base s upd k) := by
    dsimp only [buildRev]
    rw [if_pos heq_s]
  have h3 : upd i (buildRev n base s upd k) = upd i (buildRev n base s upd s.val) := by
    apply hdep i
    intro j hij
    have hj_gt : i.val < j.val := hij
    exact (buildRev_stable n base s upd (by omega : k ≤ s.val) (by omega : s.val ≤ j.val + k)).symm
  exact h1.trans (h2.trans h3)

private def isGreedyAt {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (c : G.Coloring (Fin 4)) (i : Fin n) : Prop :=
  c (v i) = minColor (Finset.univ \ (outN G v i).image (fun j => c (v j)))

private noncomputable def betaIdx {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (c : G.Coloring (Fin 4)) (s : Fin n) (g : Fin 4) : Fin n → Fin 4 :=
  buildRev n (fun j => if j = s then g else c (v j)) s
    (fun i f => minColor (Finset.univ \ (outN G v i).image f)) s.val

private lemma betaIdx_s {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (c : G.Coloring (Fin 4)) (s : Fin n) (g : Fin 4) :
    betaIdx G v c s g s = g := by
  dsimp only [betaIdx]
  rw [buildRev_ge n _ s _ s.val le_rfl]
  simp

private lemma betaIdx_gt {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (c : G.Coloring (Fin 4)) (s : Fin n) (g : Fin 4) {j : Fin n} (hsj : s < j) :
    betaIdx G v c s g j = c (v j) := by
  dsimp only [betaIdx]
  rw [buildRev_ge n _ s _ s.val hsj.le]
  simp [ne_of_gt hsj]

private lemma betaIdx_greedy_lt {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (c : G.Coloring (Fin 4)) (s : Fin n) (g : Fin 4) {i : Fin n} (his : i < s) :
    betaIdx G v c s g i = minColor (Finset.univ \ (outN G v i).image (betaIdx G v c s g)) := by
  dsimp only [betaIdx]
  refine buildRev_eq_upd n _ s _ ?_ his
  intro i' f₁ f₂ hfj
  congr 2
  ext col
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, (hfj j (mem_outN.mp hj).1).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, hfj j (mem_outN.mp hj).1⟩

private lemma betaIdx_greedy_le {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (c : G.Coloring (Fin 4)) (s : Fin n)
    {g : Fin 4} (hg_def : g = minColor (Finset.univ \ (outN G v s).image (fun j => c (v j))))
    {i : Fin n} (his : i ≤ s) :
    betaIdx G v c s g i = minColor (Finset.univ \ (outN G v i).image (betaIdx G v c s g)) := by
  rcases lt_or_eq_of_le his with hlt | heq
  · exact betaIdx_greedy_lt G v c s g hlt
  · rw [heq]
    have himg : (outN G v s).image (betaIdx G v c s g) = (outN G v s).image (fun j => c (v j)) := by
      ext col
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, (betaIdx_gt G v c s g (mem_outN.mp hj).1).symm⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, betaIdx_gt G v c s g (mem_outN.mp hj).1⟩
    rw [himg, betaIdx_s, hg_def]

private noncomputable def nIn {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n) (s i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => i < j ∧ j ≤ s ∧ G.Adj (v i) (v j))

private noncomputable def nOut {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n) (s i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => s < j ∧ G.Adj (v i) (v j))

private noncomputable def listAt {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (c : G.Coloring (Fin 4)) (s i : Fin n) : Finset (Fin 4) :=
  Finset.univ \ (nOut G v s i).image (fun j => c (v j))

private noncomputable def muIdx {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (c : G.Coloring (Fin 4)) (s : Fin n) (g : Fin 4) : Fin n → Fin 4 :=
  buildRev n (fun j => c (v j)) s
    (fun i f => minColor ((Finset.univ \ (outN G v i).image f).filter
      (fun col => max (c (v i)) (betaIdx G v c s g i) ≤ col))) s.val

private noncomputable def mAvail {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (c : G.Coloring (Fin 4)) (s : Fin n) (g : Fin 4) (i : Fin n) : Finset (Fin 4) :=
  (Finset.univ \ (outN G v i).image (muIdx G v c s g)).filter
    (fun col => max (c (v i)) (betaIdx G v c s g i) ≤ col)

private lemma muIdx_ge {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (c : G.Coloring (Fin 4)) (s : Fin n) (g : Fin 4) {j : Fin n} (hj : s ≤ j) :
    muIdx G v c s g j = c (v j) :=
  buildRev_ge n _ s _ s.val hj

private lemma muIdx_eq_lt {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (c : G.Coloring (Fin 4)) (s : Fin n) (g : Fin 4) {i : Fin n} (his : i < s) :
    muIdx G v c s g i = minColor (mAvail G v c s g i) := by
  dsimp only [muIdx, mAvail]
  refine buildRev_eq_upd n _ s _ ?_ his
  intro i' f₁ f₂ hfj
  congr 3
  ext col
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, (hfj j (mem_outN.mp hj).1).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, hfj j (mem_outN.mp hj).1⟩

private lemma outN_eq_union {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    {s i : Fin n} (his : i < s) : outN G v i = nIn G v s i ∪ nOut G v s i := by
  ext j
  simp only [outN, nIn, nOut, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hij, hadj⟩
    by_cases hjs : j ≤ s
    · exact Or.inl ⟨hij, hjs, hadj⟩
    · exact Or.inr ⟨lt_of_not_ge hjs, hadj⟩
  · rintro (⟨hij, _, hadj⟩ | ⟨hsj, hadj⟩)
    · exact ⟨hij, hadj⟩
    · exact ⟨lt_trans his hsj, hadj⟩

private lemma nIn_nOut_disjoint {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n) (s i : Fin n) :
    Disjoint (nIn G v s i) (nOut G v s i) := by
  refine Finset.disjoint_left.mpr fun j hj1 hj2 => ?_
  have h1 : j ≤ s := (Finset.mem_filter.mp hj1).2.2.1
  have h2 : s < j := (Finset.mem_filter.mp hj2).2.1
  exact not_le_of_gt h2 h1

private lemma nIn_nOut_cards {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (hv : ∀ i : Fin n, (outN G v i).card ≤ 2) {s i : Fin n} (his : i < s) :
    (nIn G v s i).card + (nOut G v s i).card ≤ 2 := by
  rw [← Finset.card_union_of_disjoint (nIn_nOut_disjoint G v s i), ← outN_eq_union G v his]
  exact hv i

private lemma listAt_card {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (hv : ∀ i : Fin n, (outN G v i).card ≤ 2) (c : G.Coloring (Fin 4))
    {s i : Fin n} (his : i < s) :
    (nIn G v s i).card + 2 ≤ (listAt G v c s i).card := by
  have hsub : (Finset.univ : Finset (Fin 4)) ⊆ listAt G v c s i ∪ (nOut G v s i).image (fun j => c (v j)) := by
    intro x _
    by_cases hx : x ∈ (nOut G v s i).image (fun j => c (v j))
    · exact Finset.mem_union_right _ hx
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
  have hle4 : 4 ≤ (listAt G v c s i).card + ((nOut G v s i).image (fun j => c (v j))).card := by
    have hun := Finset.card_union_le (listAt G v c s i) ((nOut G v s i).image (fun j => c (v j)))
    have h1 := Finset.card_le_card hsub
    have huniv : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
    omega
  have himg : ((nOut G v s i).image (fun j => c (v j))).card ≤ (nOut G v s i).card := Finset.card_image_le
  have hsum := nIn_nOut_cards G v hv his
  omega

private lemma sdiff_muIdx_eq {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (c : G.Coloring (Fin 4)) (s : Fin n) (g : Fin 4) {i : Fin n} (his : i < s) :
    Finset.univ \ (outN G v i).image (muIdx G v c s g) =
      listAt G v c s i \ (nIn G v s i).image (muIdx G v c s g) := by
  ext col
  rw [outN_eq_union G v his, Finset.image_union]
  have himg_out : (nOut G v s i).image (muIdx G v c s g) = (nOut G v s i).image (fun j => c (v j)) := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, (muIdx_ge G v c s g (Finset.mem_filter.mp hj).2.1.le).symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, muIdx_ge G v c s g (Finset.mem_filter.mp hj).2.1.le⟩
  rw [himg_out]
  simp only [listAt, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_or]
  tauto

private lemma mAvail_nonempty_of_max1 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (hv : ∀ i : Fin n, (outN G v i).card ≤ 2) (c : G.Coloring (Fin 4))
    (s : Fin n) (g : Fin 4) {i : Fin n} (his : i < s)
    (hmax1 : max (c (v i)) (betaIdx G v c s g i) = 1) :
    (mAvail G v c s g i).Nonempty := by
  let L1 := (listAt G v c s i).filter (fun col : Fin 4 => (1 : Fin 4) ≤ col)
  have hL1_card : (listAt G v c s i).card ≤ L1.card + 1 := by
    have hsub : listAt G v c s i ⊆ insert (0 : Fin 4) L1 := by
      intro col hcol
      by_cases hc0 : col = 0
      · subst hc0; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hcol, ?_⟩)
        change 1 ≤ col.val
        have : col.val ≠ 0 := fun h => hc0 (Fin.ext h)
        omega
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le (0 : Fin 4) L1
    omega
  have hlt : ((nIn G v s i).image (muIdx G v c s g)).card < L1.card := by
    have h1 := listAt_card G v hv c his
    have h2 : ((nIn G v s i).image (muIdx G v c s g)).card ≤ (nIn G v s i).card := Finset.card_image_le
    omega
  rcases exists_mem_sdiff_of_card_lt hlt with ⟨col, hcol⟩
  rw [Finset.mem_sdiff, Finset.mem_filter] at hcol
  refine ⟨col, Finset.mem_filter.mpr ⟨?_, hmax1 ▸ hcol.1.2⟩⟩
  rw [sdiff_muIdx_eq G v c s g his]
  exact Finset.mem_sdiff.mpr ⟨hcol.1.1, hcol.2⟩

private lemma two_three_sub_listAt {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (hv : ∀ i : Fin n, (outN G v i).card ≤ 2) (c : G.Coloring (Fin 4))
    (s : Fin n) (g : Fin 4) (_hg_def : g = minColor (Finset.univ \ (outN G v s).image (fun j => c (v j))))
    (hgreedy : ∀ i : Fin n, i < s → isGreedyAt G v c i)
    {i : Fin n} (his : i < s) (hmax2 : max (c (v i)) (betaIdx G v c s g i) = 2) :
    ({2, 3} : Finset (Fin 4)) ⊆ listAt G v c s i := by
  have hS_c_card : 2 ≤ (Finset.univ \ (outN G v i).image (fun j => c (v j))).card :=
    card_fin4_sdiff_ge ((Finset.card_image_le).trans (hv i))
  have hS_β_card : 2 ≤ (Finset.univ \ (outN G v i).image (betaIdx G v c s g)).card :=
    card_fin4_sdiff_ge ((Finset.card_image_le).trans (hv i))
  intro col hcol
  have hcol23 : col = 2 ∨ col = 3 := by simpa using hcol
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
  rcases Finset.mem_image.mp hm with ⟨k, hk, hck⟩
  have hsk : s < k := (Finset.mem_filter.mp hk).2.1
  have hadj : G.Adj (v i) (v k) := (Finset.mem_filter.mp hk).2.2
  have hik : i < k := lt_trans his hsk
  have hk_out : k ∈ outN G v i := mem_outN.mpr ⟨hik, hadj⟩
  have hmax_cases : c (v i) = 2 ∨ betaIdx G v c s g i = 2 := by
    rcases max_choice (c (v i)) (betaIdx G v c s g i) with h | h
    · exact Or.inl (h ▸ hmax2)
    · exact Or.inr (h ▸ hmax2)
  rcases hmax_cases with hci2 | hβi2
  · rcases hcol23 with rfl | rfl
    · exact c.valid hadj (hci2.trans hck.symm)
    · have h3 : (3 : Fin 4) ∈ Finset.univ \ (outN G v i).image (fun j => c (v j)) := by
        have hg_i := hgreedy i his
        dsimp only [isGreedyAt] at hg_i
        rw [hg_i] at hci2
        exact (minColor_le_two_of_two_le_card hS_c_card).2 hci2
      exact (Finset.mem_sdiff.mp h3).2 (Finset.mem_image.mpr ⟨k, hk_out, hck⟩)
  · have hβk : betaIdx G v c s g k = c (v k) := betaIdx_gt G v c s g hsk
    rcases hcol23 with rfl | rfl
    · have hβ_mem : betaIdx G v c s g i ∈ Finset.univ \ (outN G v i).image (betaIdx G v c s g) := by
        rw [betaIdx_greedy_lt G v c s g his]
        exact minColor_mem (Finset.card_pos.mp (by omega))
      exact (Finset.mem_sdiff.mp hβ_mem).2
        (Finset.mem_image.mpr ⟨k, hk_out, hβk.trans (hck.trans hβi2.symm)⟩)
    · have h3 : (3 : Fin 4) ∈ Finset.univ \ (outN G v i).image (betaIdx G v c s g) := by
        rw [betaIdx_greedy_lt G v c s g his] at hβi2
        exact (minColor_le_two_of_two_le_card hS_β_card).2 hβi2
      exact (Finset.mem_sdiff.mp h3).2 (Finset.mem_image.mpr ⟨k, hk_out, hβk.trans hck⟩)

private lemma mAvail_nonempty_of_23_witness {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (hv : ∀ i : Fin n, (outN G v i).card ≤ 2) (c : G.Coloring (Fin 4))
    (s : Fin n) (g : Fin 4) (_hg_def : g = minColor (Finset.univ \ (outN G v s).image (fun j => c (v j))))
    (hgreedy : ∀ i : Fin n, i < s → isGreedyAt G v c i)
    {i : Fin n} (his : i < s) (hmax2 : max (c (v i)) (betaIdx G v c s g i) = 2)
    (hwit : (nIn G v s i).card ≤ 1 ∨ ∃ j₁ ∈ nIn G v s i, muIdx G v c s g j₁ ∉ ({2, 3} : Finset (Fin 4))) :
    (mAvail G v c s g i).Nonempty := by
  have h23 : ({2, 3} : Finset (Fin 4)) ⊆ listAt G v c s i :=
    two_three_sub_listAt G v hv c s g _hg_def hgreedy his hmax2
  have hcard23 : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
  rcases hwit with hcard1 | ⟨j₁, hj₁, hj₁_not23⟩
  · have hlt : ((nIn G v s i).image (muIdx G v c s g)).card < ({2, 3} : Finset (Fin 4)).card := by
      have h1 : ((nIn G v s i).image (muIdx G v c s g)).card ≤ (nIn G v s i).card := Finset.card_image_le
      omega
    rcases exists_mem_sdiff_of_card_lt hlt with ⟨col, hcol⟩
    rw [Finset.mem_sdiff] at hcol
    refine ⟨col, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · rw [sdiff_muIdx_eq G v c s g his]
      exact Finset.mem_sdiff.mpr ⟨h23 hcol.1, hcol.2⟩
    · have hcol23 : col = 2 ∨ col = 3 := by simpa using hcol.1
      rw [hmax2]
      rcases hcol23 with rfl | rfl <;> decide
  · have hlt : (((nIn G v s i).erase j₁).image (muIdx G v c s g)).card < ({2, 3} : Finset (Fin 4)).card := by
      have h1 : (((nIn G v s i).erase j₁).image (muIdx G v c s g)).card ≤ ((nIn G v s i).erase j₁).card :=
        Finset.card_image_le
      have h2 : ((nIn G v s i).erase j₁).card = (nIn G v s i).card - 1 := Finset.card_erase_of_mem hj₁
      have h3 := nIn_nOut_cards G v hv his
      omega
    rcases exists_mem_sdiff_of_card_lt hlt with ⟨col, hcol⟩
    rw [Finset.mem_sdiff] at hcol
    have hcol_notin : col ∉ (nIn G v s i).image (muIdx G v c s g) := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
      by_cases hjj₁ : j = j₁
      · subst hjj₁; exact hj₁_not23 hcol.1
      · exact hcol.2 (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hjj₁, hj⟩, rfl⟩)
    refine ⟨col, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · rw [sdiff_muIdx_eq G v c s g his]
      exact Finset.mem_sdiff.mpr ⟨h23 hcol.1, hcol_notin⟩
    · have hcol23 : col = 2 ∨ col = 3 := by simpa using hcol.1
      rw [hmax2]
      rcases hcol23 with rfl | rfl <;> decide

private lemma beta_out_ne {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (hv : ∀ i : Fin n, (outN G v i).card ≤ 2) (c : G.Coloring (Fin 4))
    (s : Fin n) {g : Fin 4}
    (hg_def : g = minColor (Finset.univ \ (outN G v s).image (fun j => c (v j))))
    {i j : Fin n} (hij : i < j) (hadj : G.Adj (v i) (v j)) :
    betaIdx G v c s g i ≠ betaIdx G v c s g j := by
  by_cases his : i ≤ s
  · have hS_β_card : 2 ≤ (Finset.univ \ (outN G v i).image (betaIdx G v c s g)).card :=
      card_fin4_sdiff_ge ((Finset.card_image_le).trans (hv i))
    have hmem : betaIdx G v c s g i ∈ Finset.univ \ (outN G v i).image (betaIdx G v c s g) := by
      rw [betaIdx_greedy_le G v c s hg_def his]
      exact minColor_mem (Finset.card_pos.mp (by omega))
    intro heq
    exact (Finset.mem_sdiff.mp hmem).2
      (Finset.mem_image.mpr ⟨j, mem_outN.mpr ⟨hij, hadj⟩, heq.symm⟩)
  · have hsi : s < i := lt_of_not_ge his
    have hsj : s < j := lt_trans hsi hij
    rw [betaIdx_gt G v c s g hsi, betaIdx_gt G v c s g hsj]
    exact c.valid hadj

private lemma two_neighbors_exhaust {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (hv : ∀ i : Fin n, (outN G v i).card ≤ 2) {i j k : Fin n}
    (hj : j ∈ outN G v i) (hk : k ∈ outN G v i) (hne : j ≠ k) :
    ∀ u ∈ outN G v i, u = j ∨ u = k := by
  intro u hu
  have hcard2 : (outN G v i).card ≤ 2 := hv i
  have hsub2 : ({j, k} : Finset (Fin n)) ⊆ outN G v i := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hj
    · rw [Finset.mem_singleton.mp hx']; exact hk
  have hcard_pair : ({j, k} : Finset (Fin n)).card = 2 := Finset.card_pair hne
  have heq_set : ({j, k} : Finset (Fin n)) = outN G v i :=
    Finset.eq_of_subset_of_card_le hsub2 (by omega)
  have hx : u ∈ ({j, k} : Finset (Fin n)) := heq_set.symm ▸ hu
  simpa using hx

private lemma branchA_ind {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (hv : ∀ i : Fin n, (outN G v i).card ≤ 2) (c : G.Coloring (Fin 4))
    (s : Fin n) (hgreedy : ∀ i : Fin n, i < s → isGreedyAt G v c i)
    {g : Fin 4} (hg_def : g = minColor (Finset.univ \ (outN G v s).image (fun j => c (v j))))
    (hcs_ne_g : c (v s) ≠ g) (hg_le_cs : g ≤ c (v s)) (hg0 : g ≠ 0) :
    ∀ d : ℕ, ∀ i : Fin n, i ≤ s → s.val - i.val = d →
      (c (v i) = 0 ↔ betaIdx G v c s g i = 0) ∧
      ((i < s → (mAvail G v c s g i).Nonempty) ∧ max (c (v i)) (betaIdx G v c s g i) ≤ muIdx G v c s g i) ∧
      (c (v i) = betaIdx G v c s g i → muIdx G v c s g i = c (v i)) := by
  have hg_lt_cs : g < c (v s) := lt_of_le_of_ne hg_le_cs (Ne.symm hcs_ne_g)
  have hg_pos : 0 < g := Fin.pos_of_ne_zero hg0
  have hcs_pos : 0 < c (v s) := lt_trans hg_pos hg_lt_cs
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i his hd
    by_cases his_eq : i = s
    · subst i
      have hc0 : c (v s) ≠ 0 := ne_of_gt hcs_pos
      have hβ0 : betaIdx G v c s g s ≠ 0 := by rw [betaIdx_s]; exact hg0
      refine ⟨⟨fun h => absurd h hc0, fun h => absurd h hβ0⟩,
              ⟨fun hss => absurd hss (lt_irrefl s), ?_⟩,
              fun hcb => absurd (hcb.trans (betaIdx_s G v c s g)) hcs_ne_g⟩
      rw [muIdx_ge G v c s g le_rfl, betaIdx_s]
      exact max_le le_rfl hg_le_cs
    · have hlt_s : i < s := lt_of_le_of_ne his his_eq
      have hIH_on : ∀ j ∈ outN G v i, j ≤ s →
          (c (v j) = 0 ↔ betaIdx G v c s g j = 0) ∧
          ((j < s → (mAvail G v c s g j).Nonempty) ∧ max (c (v j)) (betaIdx G v c s g j) ≤ muIdx G v c s g j) ∧
          (c (v j) = betaIdx G v c s g j → muIdx G v c s g j = c (v j)) := by
        intro j hj hjs
        have hij : i.val < j.val := (mem_outN.mp hj).1
        have hjs_val : j.val ≤ s.val := hjs
        have his_val : i.val < s.val := hlt_s
        exact ih (s.val - j.val) (by omega) j hjs rfl
      have hS_c_card : 2 ≤ (Finset.univ \ (outN G v i).image (fun j => c (v j))).card :=
        card_fin4_sdiff_ge ((Finset.card_image_le).trans (hv i))
      have hS_β_card : 2 ≤ (Finset.univ \ (outN G v i).image (betaIdx G v c s g)).card :=
        card_fin4_sdiff_ge ((Finset.card_image_le).trans (hv i))
      have hS_c_ne : (Finset.univ \ (outN G v i).image (fun j => c (v j))).Nonempty :=
        Finset.card_pos.mp (by omega)
      have hS_β_ne : (Finset.univ \ (outN G v i).image (betaIdx G v c s g)).Nonempty :=
        Finset.card_pos.mp (by omega)
      have hc_eq : c (v i) = minColor (Finset.univ \ (outN G v i).image (fun j => c (v j))) :=
        hgreedy i hlt_s
      have hp1 : c (v i) = 0 ↔ betaIdx G v c s g i = 0 := by
        rw [hc_eq, betaIdx_greedy_lt G v c s g hlt_s,
            minColor_eq_zero_iff hS_c_ne, minColor_eq_zero_iff hS_β_ne]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hc0 hm
          rcases hm with ⟨j, hj, hβ0⟩
          apply hc0
          refine ⟨j, hj, ?_⟩
          by_cases hjs : j ≤ s
          · exact (hIH_on j hj hjs).1.mpr hβ0
          · rw [← betaIdx_gt G v c s g (lt_of_not_ge hjs)]
            exact hβ0
        · intro hβ0 hm
          rcases hm with ⟨j, hj, hc0⟩
          apply hβ0
          refine ⟨j, hj, ?_⟩
          by_cases hjs : j ≤ s
          · exact (hIH_on j hj hjs).1.mp hc0
          · rw [betaIdx_gt G v c s g (lt_of_not_ge hjs)]
            exact hc0
      have hp2_ne : (mAvail G v c s g i).Nonempty := by
        have hc2 : c (v i) ≤ 2 := by
          rw [hc_eq]
          exact (minColor_le_two_of_two_le_card hS_c_card).1
        have hβ2 : betaIdx G v c s g i ≤ 2 := by
          rw [betaIdx_greedy_lt G v c s g hlt_s]
          exact (minColor_le_two_of_two_le_card hS_β_card).1
        have hmax_le2 : max (c (v i)) (betaIdx G v c s g i) ≤ 2 := max_le hc2 hβ2
        rcases fin4_le_two_cases _ hmax_le2 with hm0 | hm1 | hm2
        · have hc0 : c (v i) = 0 := Fin.le_zero_iff.mp (hm0 ▸ le_max_left _ _)
          refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩, hm0 ▸ le_rfl⟩⟩
          rcases Finset.mem_image.mp hm with ⟨j, hj, hμ0⟩
          have hadj : G.Adj (v i) (v j) := (mem_outN.mp hj).2
          by_cases hjs : j ≤ s
          · have hle_j := (hIH_on j hj hjs).2.1.2
            have hcj0 : c (v j) = 0 :=
              Fin.le_zero_iff.mp ((le_max_left _ _).trans (hle_j.trans (le_of_eq hμ0)))
            exact c.valid hadj (hc0.trans hcj0.symm)
          · rw [muIdx_ge G v c s g (lt_of_not_ge hjs).le] at hμ0
            exact c.valid hadj (hc0.trans hμ0.symm)
        · exact mAvail_nonempty_of_max1 G v hv c s g hlt_s hm1
        · refine mAvail_nonempty_of_23_witness G v hv c s g hg_def hgreedy hlt_s hm2 ?_
          by_cases hcard1 : (nIn G v s i).card ≤ 1
          · exact Or.inl hcard1
          · refine Or.inr ?_
            have hN_in2 : (nIn G v s i).card = 2 := by have := nIn_nOut_cards G v hv hlt_s; omega
            have hN_out0 : nOut G v s i = ∅ := by
              have hsum := nIn_nOut_cards G v hv hlt_s
              exact Finset.card_eq_zero.mp (by omega)
            have hout_eq_Nin : outN G v i = nIn G v s i := by
              rw [outN_eq_union G v hlt_s, hN_out0, Finset.union_empty]
            have hmax_c_or_β : c (v i) = 2 ∨ betaIdx G v c s g i = 2 := by
              rcases max_choice (c (v i)) (betaIdx G v c s g i) with h | h
              · exact Or.inl (h ▸ hm2)
              · exact Or.inr (h ▸ hm2)
            rcases hmax_c_or_β with hci2 | hβi2
            · have h0_img : (0 : Fin 4) ∈ (outN G v i).image (fun j => c (v j)) := by
                by_contra h0n
                have hc0 := (minColor_eq_zero_iff hS_c_ne).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0n⟩)
                rw [← hc_eq, hci2] at hc0
                exact absurd hc0 (by decide)
              rcases Finset.mem_image.mp h0_img with ⟨j₁, hj₁_out, hcj₁⟩
              have hj₁_in : j₁ ∈ nIn G v s i := hout_eq_Nin ▸ hj₁_out
              have hjs : j₁ ≤ s := (Finset.mem_filter.mp hj₁_in).2.2.1
              have hβj₁ : betaIdx G v c s g j₁ = 0 := (hIH_on j₁ hj₁_out hjs).1.mp hcj₁
              have hμj₁ : muIdx G v c s g j₁ = 0 := ((hIH_on j₁ hj₁_out hjs).2.2 (hcj₁.trans hβj₁.symm)).trans hcj₁
              refine ⟨j₁, hj₁_in, ?_⟩
              rw [hμj₁]
              decide
            · have h0_img : (0 : Fin 4) ∈ (outN G v i).image (betaIdx G v c s g) := by
                by_contra h0n
                have hβ0 := (minColor_eq_zero_iff hS_β_ne).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0n⟩)
                rw [← betaIdx_greedy_lt G v c s g hlt_s, hβi2] at hβ0
                exact absurd hβ0 (by decide)
              rcases Finset.mem_image.mp h0_img with ⟨j₁, hj₁_out, hβj₁⟩
              have hj₁_in : j₁ ∈ nIn G v s i := hout_eq_Nin ▸ hj₁_out
              have hjs : j₁ ≤ s := (Finset.mem_filter.mp hj₁_in).2.2.1
              have hcj₁ : c (v j₁) = 0 := (hIH_on j₁ hj₁_out hjs).1.mpr hβj₁
              have hμj₁ : muIdx G v c s g j₁ = 0 := ((hIH_on j₁ hj₁_out hjs).2.2 (hcj₁.trans hβj₁.symm)).trans hcj₁
              refine ⟨j₁, hj₁_in, ?_⟩
              rw [hμj₁]
              decide
      have hp2_le : max (c (v i)) (betaIdx G v c s g i) ≤ muIdx G v c s g i := by
        rw [muIdx_eq_lt G v c s g hlt_s]
        exact (Finset.mem_filter.mp (minColor_mem hp2_ne)).2
      have hp3 : c (v i) = betaIdx G v c s g i → muIdx G v c s g i = c (v i) := by
        intro hcb
        have hnotin : c (v i) ∉ (outN G v i).image (muIdx G v c s g) := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨j, hj, hμj⟩
          have hij : i < j := (mem_outN.mp hj).1
          have hadj : G.Adj (v i) (v j) := (mem_outN.mp hj).2
          have hjs : j ≤ s := by
            by_contra hnot
            rw [muIdx_ge G v c s g (lt_of_not_ge hnot).le] at hμj
            exact c.valid hadj hμj.symm
          have hle_j := (hIH_on j hj hjs).2.1.2
          have hcj_lt : c (v j) < c (v i) :=
            lt_of_le_of_ne ((le_max_left _ _).trans (hle_j.trans (le_of_eq hμj)))
              (fun h => c.valid hadj h.symm)
          have hβj_lt : betaIdx G v c s g j < c (v i) :=
            lt_of_le_of_ne ((le_max_right _ _).trans (hle_j.trans (le_of_eq hμj)))
              (fun h => beta_out_ne G v hv c s hg_def hij hadj (hcb.symm.trans h.symm))
          have hc_le2 : c (v i) ≤ 2 := by
            rw [hc_eq]
            exact (minColor_le_two_of_two_le_card hS_c_card).1
          rcases fin4_le_two_cases _ hc_le2 with h0 | h1 | h2
          · rw [h0] at hcj_lt; exact absurd hcj_lt (Fin.not_lt_zero _)
          · rw [h1] at hcj_lt hβj_lt
            have hcj0 : c (v j) = 0 := Fin.ext (by change (c (v j)).val < 1 at hcj_lt; omega)
            have hβj0 : betaIdx G v c s g j = 0 := Fin.ext (by change (betaIdx G v c s g j).val < 1 at hβj_lt; omega)
            have hμj0 := ((hIH_on j hj hjs).2.2 (hcj0.trans hβj0.symm)).trans hcj0
            rw [hμj0, h1] at hμj
            exact absurd hμj (by decide)
          · have hcb_j_ne : c (v j) ≠ betaIdx G v c s g j := by
              intro hsame
              have hμj_eq := (hIH_on j hj hjs).2.2 hsame
              rw [hμj_eq] at hμj
              rw [hμj] at hcj_lt
              exact lt_irrefl _ hcj_lt
            rw [h2] at hcj_lt hβj_lt
            have hcj0_iff := (hIH_on j hj hjs).1
            have hcj_01 : c (v j) = 0 ∨ c (v j) = 1 := by
              change (c (v j)).val < 2 at hcj_lt
              rcases (by omega : (c (v j)).val = 0 ∨ (c (v j)).val = 1) with ha | hb
              · exact Or.inl (Fin.ext ha)
              · exact Or.inr (Fin.ext hb)
            have hβj_01 : betaIdx G v c s g j = 0 ∨ betaIdx G v c s g j = 1 := by
              change (betaIdx G v c s g j).val < 2 at hβj_lt
              rcases (by omega : (betaIdx G v c s g j).val = 0 ∨ (betaIdx G v c s g j).val = 1) with ha | hb
              · exact Or.inl (Fin.ext ha)
              · exact Or.inr (Fin.ext hb)
            rcases hcj_01 with hcj0 | hcj1
            · exact hcb_j_ne (hcj0.trans (hcj0_iff.mp hcj0).symm)
            · rcases hβj_01 with hβj0 | hβj1
              · rw [hcj0_iff.mpr hβj0] at hcj1
                exact absurd hcj1 (by decide)
              · exact hcb_j_ne (hcj1.trans hβj1.symm)
        have hmem_c : c (v i) ∈ mAvail G v c s g i := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotin⟩, ?_⟩
          rw [← hcb, max_self]
        have hle1 : muIdx G v c s g i ≤ c (v i) := by
          rw [muIdx_eq_lt G v c s g hlt_s]
          exact minColor_le hp2_ne hmem_c
        have hle2 : c (v i) ≤ muIdx G v c s g i := (le_max_left _ _).trans hp2_le
        exact le_antisymm hle1 hle2
      exact ⟨hp1, ⟨fun _ => hp2_ne, hp2_le⟩, hp3⟩

private lemma branchB_hp4_col2 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (hv : ∀ i : Fin n, (outN G v i).card ≤ 2) (bip : G.Coloring (Fin 2))
    (c : G.Coloring (Fin 4)) (s : Fin n) (hgreedy : ∀ i : Fin n, i < s → isGreedyAt G v c i)
    {g : Fin 4} (hg_def : g = minColor (Finset.univ \ (outN G v s).image (fun j => c (v j))))
    (hadj_opp : ∀ i j : Fin n, G.Adj (v i) (v j) → (bip (v i) = bip (v s) ↔ bip (v j) ≠ bip (v s)))
    {i j : Fin n} (hlt_s : i < s) (hj : j ∈ outN G v i) (hjs : j ≤ s)
    (hcb : c (v i) = betaIdx G v c s g i) (h2 : c (v i) = 2)
    (hμj : muIdx G v c s g j = c (v i))
    (hIH_on : ∀ j' ∈ outN G v i, j' ≤ s →
      ((bip (v j') = bip (v s) → c (v j') = 0 → betaIdx G v c s g j' = 0) ∧
       (bip (v j') ≠ bip (v s) → betaIdx G v c s g j' = 0 → c (v j') = 0)) ∧
      ((bip (v j') = bip (v s) → betaIdx G v c s g j' = 1 → c (v j') = 1) ∧
       (bip (v j') ≠ bip (v s) → c (v j') = 1 → betaIdx G v c s g j' = 1)) ∧
      ((j' < s → (mAvail G v c s g j').Nonempty) ∧ max (c (v j')) (betaIdx G v c s g j') ≤ muIdx G v c s g j') ∧
      (c (v j') = betaIdx G v c s g j' → muIdx G v c s g j' = c (v j'))) :
    False := by
  have hij : i < j := (mem_outN.mp hj).1
  have hadj : G.Adj (v i) (v j) := (mem_outN.mp hj).2
  have hc_eq : c (v i) = minColor (Finset.univ \ (outN G v i).image (fun j => c (v j))) := hgreedy i hlt_s
  have hS_c_card : 2 ≤ (Finset.univ \ (outN G v i).image (fun j => c (v j))).card :=
    card_fin4_sdiff_ge ((Finset.card_image_le).trans (hv i))
  have hS_β_card : 2 ≤ (Finset.univ \ (outN G v i).image (betaIdx G v c s g)).card :=
    card_fin4_sdiff_ge ((Finset.card_image_le).trans (hv i))
  have hS_c_ne : (Finset.univ \ (outN G v i).image (fun j => c (v j))).Nonempty := Finset.card_pos.mp (by omega)
  have hS_β_ne : (Finset.univ \ (outN G v i).image (betaIdx G v c s g)).Nonempty := Finset.card_pos.mp (by omega)
  have hle_j := (hIH_on j hj hjs).2.2.1.2
  have hcj_lt : c (v j) < 2 := h2 ▸ lt_of_le_of_ne ((le_max_left _ _).trans (hle_j.trans (le_of_eq hμj)))
    (fun h => c.valid hadj h.symm)
  have hβj_lt : betaIdx G v c s g j < 2 := h2 ▸ lt_of_le_of_ne
    ((le_max_right _ _).trans (hle_j.trans (le_of_eq hμj)))
    (fun h => beta_out_ne G v hv c s hg_def hij hadj (hcb.symm.trans h.symm))
  have hcb_j_ne : c (v j) ≠ betaIdx G v c s g j := by
    intro hsame
    have hμj_eq := (hIH_on j hj hjs).2.2.2 hsame
    have hcon : c (v j) = 2 := hμj_eq.symm.trans (hμj.trans h2)
    rw [hcon] at hcj_lt
    exact lt_irrefl _ hcj_lt
  by_cases h0L : (0 : Fin 4) ∈ listAt G v c s i
  · by_cases h1L : (1 : Fin 4) ∈ listAt G v c s i
    · have h2_β : betaIdx G v c s g i = 2 := hcb.symm.trans h2
      have hcj_01 : c (v j) = 0 ∨ c (v j) = 1 := by
        change (c (v j)).val < 2 at hcj_lt
        rcases (by omega : (c (v j)).val = 0 ∨ (c (v j)).val = 1) with ha | hb
        · exact Or.inl (Fin.ext ha)
        · exact Or.inr (Fin.ext hb)
      have hβj_01 : betaIdx G v c s g j = 0 ∨ betaIdx G v c s g j = 1 := by
        change (betaIdx G v c s g j).val < 2 at hβj_lt
        rcases (by omega : (betaIdx G v c s g j).val = 0 ∨ (betaIdx G v c s g j).val = 1) with ha | hb
        · exact Or.inl (Fin.ext ha)
        · exact Or.inr (Fin.ext hb)
      by_cases hAi : bip (v i) = bip (v s)
      · have hnotAj : bip (v j) ≠ bip (v s) := (hadj_opp i j hadj).mp hAi
        have hcj0 : c (v j) = 0 := by
          rcases hcj_01 with h0' | h1'
          · exact h0'
          · exact absurd (h1'.trans ((hIH_on j hj hjs).2.1.2 hnotAj h1').symm) hcb_j_ne
        have hβj1 : betaIdx G v c s g j = 1 := by
          rcases hβj_01 with h0' | h1'
          · exact absurd (((hIH_on j hj hjs).1.2 hnotAj h0').trans h0'.symm) hcb_j_ne
          · exact h1'
        have h0_img : (0 : Fin 4) ∈ (outN G v i).image (betaIdx G v c s g) := by
          by_contra h0n
          have hβ0 := (minColor_eq_zero_iff hS_β_ne).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0n⟩)
          rw [← betaIdx_greedy_lt G v c s g hlt_s, h2_β] at hβ0
          exact absurd hβ0 (by decide)
        rcases Finset.mem_image.mp h0_img with ⟨j', hj', hβj'0⟩
        have hne_jj' : j ≠ j' := fun heq => by subst heq; rw [hβj1] at hβj'0; exact absurd hβj'0 (by decide)
        have h_out_sub := two_neighbors_exhaust G v hv hj hj' hne_jj'
        have hj's : j' ≤ s := by
          by_contra hnot
          have hsj' : s < j' := lt_of_not_ge hnot
          have hj'Nout : j' ∈ nOut G v s i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsj', (mem_outN.mp hj').2⟩
          exact (Finset.mem_sdiff.mp h0L).2
            (Finset.mem_image.mpr ⟨j', hj'Nout, (betaIdx_gt G v c s g hsj').symm.trans hβj'0⟩)
        have hnotAj' : bip (v j') ≠ bip (v s) := (hadj_opp i j' (mem_outN.mp hj').2).mp hAi
        have hcj'0 : c (v j') = 0 := (hIH_on j' hj' hj's).1.2 hnotAj' hβj'0
        have h1_notin : (1 : Fin 4) ∉ (outN G v i).image (fun u => c (v u)) := by
          intro hm1
          rcases Finset.mem_image.mp hm1 with ⟨u, hu, hcu1⟩
          rcases h_out_sub u hu with rfl | rfl
          · rw [hcj0] at hcu1; exact absurd hcu1 (by decide)
          · rw [hcj'0] at hcu1; exact absurd hcu1 (by decide)
        have hle1 : c (v i) ≤ 1 := by
          rw [hc_eq]
          exact minColor_le hS_c_ne (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1_notin⟩)
        rw [h2] at hle1
        exact absurd hle1 (by decide)
      · have hAj : bip (v j) = bip (v s) := by have := hadj_opp i j hadj; tauto
        have hβj0 : betaIdx G v c s g j = 0 := by
          rcases hβj_01 with h0' | h1'
          · exact h0'
          · exact absurd (((hIH_on j hj hjs).2.1.1 hAj h1').trans h1'.symm) hcb_j_ne
        have hcj1 : c (v j) = 1 := by
          rcases hcj_01 with h0' | h1'
          · exact absurd (h0'.trans ((hIH_on j hj hjs).1.1 hAj h0').symm) hcb_j_ne
          · exact h1'
        have h0_img : (0 : Fin 4) ∈ (outN G v i).image (fun u => c (v u)) := by
          by_contra h0n
          have hc0 := (minColor_eq_zero_iff hS_c_ne).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0n⟩)
          rw [← hc_eq, h2] at hc0
          exact absurd hc0 (by decide)
        rcases Finset.mem_image.mp h0_img with ⟨j', hj', hcj'0⟩
        have hne_jj' : j ≠ j' := fun heq => by subst heq; rw [hcj1] at hcj'0; exact absurd hcj'0 (by decide)
        have h_out_sub := two_neighbors_exhaust G v hv hj hj' hne_jj'
        have hj's : j' ≤ s := by
          by_contra hnot
          have hsj' : s < j' := lt_of_not_ge hnot
          have hj'Nout : j' ∈ nOut G v s i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsj', (mem_outN.mp hj').2⟩
          exact (Finset.mem_sdiff.mp h0L).2 (Finset.mem_image.mpr ⟨j', hj'Nout, hcj'0⟩)
        have hAj' : bip (v j') = bip (v s) := by have := hadj_opp i j' (mem_outN.mp hj').2; tauto
        have hβj'0 : betaIdx G v c s g j' = 0 := (hIH_on j' hj' hj's).1.1 hAj' hcj'0
        have h1_notin : (1 : Fin 4) ∉ (outN G v i).image (betaIdx G v c s g) := by
          intro hm1
          rcases Finset.mem_image.mp hm1 with ⟨u, hu, hβu1⟩
          rcases h_out_sub u hu with rfl | rfl
          · rw [hβj0] at hβu1; exact absurd hβu1 (by decide)
          · rw [hβj'0] at hβu1; exact absurd hβu1 (by decide)
        have hle1 : betaIdx G v c s g i ≤ 1 := by
          rw [betaIdx_greedy_lt G v c s g hlt_s]
          exact minColor_le hS_β_ne (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1_notin⟩)
        rw [h2_β] at hle1
        exact absurd hle1 (by decide)
    · simp only [listAt, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_image] at h1L
      rcases h1L with ⟨k, hk, hck1⟩
      have hsk : s < k := (Finset.mem_filter.mp hk).2.1
      have hk_out : k ∈ outN G v i := mem_outN.mpr ⟨lt_trans hlt_s hsk, (Finset.mem_filter.mp hk).2.2⟩
      have hne_jk : j ≠ k := fun heq => by subst heq; exact absurd hsk (not_lt_of_ge hjs)
      have h_out_sub := two_neighbors_exhaust G v hv hj hk_out hne_jk
      have h0_img_c : (0 : Fin 4) ∈ (outN G v i).image (fun u => c (v u)) := by
        by_contra h0n
        have hc0 := (minColor_eq_zero_iff hS_c_ne).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0n⟩)
        rw [← hc_eq, h2] at hc0
        exact absurd hc0 (by decide)
      rcases Finset.mem_image.mp h0_img_c with ⟨u₁, hu₁, hcu₁0⟩
      have hcj0 : c (v j) = 0 := by
        rcases h_out_sub u₁ hu₁ with rfl | rfl
        · exact hcu₁0
        · rw [hck1] at hcu₁0; exact absurd hcu₁0 (by decide)
      have h0_img_β : (0 : Fin 4) ∈ (outN G v i).image (betaIdx G v c s g) := by
        by_contra h0n
        have hβ0 := (minColor_eq_zero_iff hS_β_ne).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0n⟩)
        rw [← betaIdx_greedy_lt G v c s g hlt_s, ← hcb, h2] at hβ0
        exact absurd hβ0 (by decide)
      rcases Finset.mem_image.mp h0_img_β with ⟨u₂, hu₂, hβu₂0⟩
      have hβj0 : betaIdx G v c s g j = 0 := by
        rcases h_out_sub u₂ hu₂ with rfl | rfl
        · exact hβu₂0
        · rw [betaIdx_gt G v c s g hsk, hck1] at hβu₂0; exact absurd hβu₂0 (by decide)
      exact hcb_j_ne (hcj0.trans hβj0.symm)
  · simp only [listAt, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_image] at h0L
    rcases h0L with ⟨k, hk, hck0⟩
    have hsk : s < k := (Finset.mem_filter.mp hk).2.1
    have hk_out : k ∈ outN G v i := mem_outN.mpr ⟨lt_trans hlt_s hsk, (Finset.mem_filter.mp hk).2.2⟩
    have hne_jk : j ≠ k := fun heq => by subst heq; exact absurd hsk (not_lt_of_ge hjs)
    have h_out_sub := two_neighbors_exhaust G v hv hj hk_out hne_jk
    have h1_img_c : (1 : Fin 4) ∈ (outN G v i).image (fun u => c (v u)) := by
      by_contra h1n
      have hle1 : c (v i) ≤ 1 := by
        rw [hc_eq]
        exact minColor_le hS_c_ne (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1n⟩)
      rw [h2] at hle1
      exact absurd hle1 (by decide)
    rcases Finset.mem_image.mp h1_img_c with ⟨u₁, hu₁, hcu₁1⟩
    have hcj1 : c (v j) = 1 := by
      rcases h_out_sub u₁ hu₁ with rfl | rfl
      · exact hcu₁1
      · rw [hck0] at hcu₁1; exact absurd hcu₁1 (by decide)
    have h1_img_β : (1 : Fin 4) ∈ (outN G v i).image (betaIdx G v c s g) := by
      by_contra h1n
      have hle1 : betaIdx G v c s g i ≤ 1 := by
        rw [betaIdx_greedy_lt G v c s g hlt_s]
        exact minColor_le hS_β_ne (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1n⟩)
      rw [← hcb, h2] at hle1
      exact absurd hle1 (by decide)
    rcases Finset.mem_image.mp h1_img_β with ⟨u₂, hu₂, hβu₂1⟩
    have hβj1 : betaIdx G v c s g j = 1 := by
      rcases h_out_sub u₂ hu₂ with rfl | rfl
      · exact hβu₂1
      · rw [betaIdx_gt G v c s g hsk, hck0] at hβu₂1; exact absurd hβu₂1 (by decide)
    exact hcb_j_ne (hcj1.trans hβj1.symm)

private lemma branchB_ind {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (hv : ∀ i : Fin n, (outN G v i).card ≤ 2) (bip : G.Coloring (Fin 2))
    (c : G.Coloring (Fin 4)) (s : Fin n) (hgreedy : ∀ i : Fin n, i < s → isGreedyAt G v c i)
    {g : Fin 4} (hg_def : g = minColor (Finset.univ \ (outN G v s).image (fun j => c (v j))))
    (hcs_ne_g : c (v s) ≠ g) (hg_le_cs : g ≤ c (v s)) (hg0 : g = 0) :
    ∀ d : ℕ, ∀ i : Fin n, i ≤ s → s.val - i.val = d →
      ((bip (v i) = bip (v s) → c (v i) = 0 → betaIdx G v c s g i = 0) ∧
       (bip (v i) ≠ bip (v s) → betaIdx G v c s g i = 0 → c (v i) = 0)) ∧
      ((bip (v i) = bip (v s) → betaIdx G v c s g i = 1 → c (v i) = 1) ∧
       (bip (v i) ≠ bip (v s) → c (v i) = 1 → betaIdx G v c s g i = 1)) ∧
      ((i < s → (mAvail G v c s g i).Nonempty) ∧ max (c (v i)) (betaIdx G v c s g i) ≤ muIdx G v c s g i) ∧
      (c (v i) = betaIdx G v c s g i → muIdx G v c s g i = c (v i)) := by
  have hg_lt_cs : g < c (v s) := lt_of_le_of_ne hg_le_cs (Ne.symm hcs_ne_g)
  have hadj_opp : ∀ i j : Fin n, G.Adj (v i) (v j) →
      (bip (v i) = bip (v s) ↔ bip (v j) ≠ bip (v s)) := by
    intro i j hadj
    have hbip := bip.valid hadj
    have hbi : (bip (v i)).val < 2 := (bip (v i)).isLt
    have hbj : (bip (v j)).val < 2 := (bip (v j)).isLt
    have hbs : (bip (v s)).val < 2 := (bip (v s)).isLt
    simp only [ne_eq, Fin.ext_iff] at hbip ⊢
    omega
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i his hd
    by_cases his_eq : i = s
    · subst i
      have hcs0 : c (v s) ≠ 0 := by
        intro hc0
        rw [hc0] at hg_lt_cs
        exact not_lt_of_ge (Fin.zero_le g) hg_lt_cs
      have hβs0 : betaIdx G v c s g s = 0 := (betaIdx_s G v c s g).trans hg0
      refine ⟨⟨fun _ hc0 => absurd hc0 hcs0, fun hns => absurd rfl hns⟩,
              ⟨fun _ hβ1 => absurd (hβs0.symm.trans hβ1) (by decide),
               fun hns => absurd rfl hns⟩,
              ⟨fun hss => absurd hss (lt_irrefl s), ?_⟩,
              fun hcb => absurd (hcb.trans (betaIdx_s G v c s g)) hcs_ne_g⟩
      rw [muIdx_ge G v c s g le_rfl, betaIdx_s]
      exact max_le le_rfl hg_le_cs
    · have hlt_s : i < s := lt_of_le_of_ne his his_eq
      have hIH_on : ∀ j ∈ outN G v i, j ≤ s →
          ((bip (v j) = bip (v s) → c (v j) = 0 → betaIdx G v c s g j = 0) ∧
           (bip (v j) ≠ bip (v s) → betaIdx G v c s g j = 0 → c (v j) = 0)) ∧
          ((bip (v j) = bip (v s) → betaIdx G v c s g j = 1 → c (v j) = 1) ∧
           (bip (v j) ≠ bip (v s) → c (v j) = 1 → betaIdx G v c s g j = 1)) ∧
          ((j < s → (mAvail G v c s g j).Nonempty) ∧ max (c (v j)) (betaIdx G v c s g j) ≤ muIdx G v c s g j) ∧
          (c (v j) = betaIdx G v c s g j → muIdx G v c s g j = c (v j)) := by
        intro j hj hjs
        have hij : i.val < j.val := (mem_outN.mp hj).1
        have hjs_val : j.val ≤ s.val := hjs
        have his_val : i.val < s.val := hlt_s
        exact ih (s.val - j.val) (by omega) j hjs rfl
      have hS_c_card : 2 ≤ (Finset.univ \ (outN G v i).image (fun j => c (v j))).card :=
        card_fin4_sdiff_ge ((Finset.card_image_le).trans (hv i))
      have hS_β_card : 2 ≤ (Finset.univ \ (outN G v i).image (betaIdx G v c s g)).card :=
        card_fin4_sdiff_ge ((Finset.card_image_le).trans (hv i))
      have hS_c_ne : (Finset.univ \ (outN G v i).image (fun j => c (v j))).Nonempty :=
        Finset.card_pos.mp (by omega)
      have hS_β_ne : (Finset.univ \ (outN G v i).image (betaIdx G v c s g)).Nonempty :=
        Finset.card_pos.mp (by omega)
      have hc_eq : c (v i) = minColor (Finset.univ \ (outN G v i).image (fun j => c (v j))) :=
        hgreedy i hlt_s
      have hp1 : (bip (v i) = bip (v s) → c (v i) = 0 → betaIdx G v c s g i = 0) ∧
          (bip (v i) ≠ bip (v s) → betaIdx G v c s g i = 0 → c (v i) = 0) := by
        constructor
        · intro hAi hc0
          rw [betaIdx_greedy_lt G v c s g hlt_s, minColor_eq_zero_iff hS_β_ne]
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
          rcases Finset.mem_image.mp hm with ⟨j, hj, hβ0⟩
          have hadj : G.Adj (v i) (v j) := (mem_outN.mp hj).2
          have hnotAj : bip (v j) ≠ bip (v s) := (hadj_opp i j hadj).mp hAi
          by_cases hjs : j ≤ s
          · have hc0_j := (hIH_on j hj hjs).1.2 hnotAj hβ0
            exact c.valid hadj (hc0.trans hc0_j.symm)
          · rw [betaIdx_gt G v c s g (lt_of_not_ge hjs)] at hβ0
            exact c.valid hadj (hc0.trans hβ0.symm)
        · intro hnotAi hβ0
          rw [hc_eq, minColor_eq_zero_iff hS_c_ne]
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
          rcases Finset.mem_image.mp hm with ⟨j, hj, hc0⟩
          have hij : i < j := (mem_outN.mp hj).1
          have hadj : G.Adj (v i) (v j) := (mem_outN.mp hj).2
          have hAj : bip (v j) = bip (v s) := by
            have := hadj_opp i j hadj
            tauto
          by_cases hjs : j ≤ s
          · have hβ0_j := (hIH_on j hj hjs).1.1 hAj hc0
            exact beta_out_ne G v hv c s hg_def hij hadj (hβ0.trans hβ0_j.symm)
          · rw [← betaIdx_gt G v c s g (lt_of_not_ge hjs)] at hc0
            exact beta_out_ne G v hv c s hg_def hij hadj (hβ0.trans hc0.symm)
      have hp2 : (bip (v i) = bip (v s) → betaIdx G v c s g i = 1 → c (v i) = 1) ∧
          (bip (v i) ≠ bip (v s) → c (v i) = 1 → betaIdx G v c s g i = 1) := by
        constructor
        · intro hAi hβ1
          have hc_le1 : c (v i) ≤ 1 := by
            rw [hc_eq]
            apply minColor_le hS_c_ne
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
            rcases Finset.mem_image.mp hm with ⟨j, hj, hc1⟩
            have hij : i < j := (mem_outN.mp hj).1
            have hadj : G.Adj (v i) (v j) := (mem_outN.mp hj).2
            have hnotAj : bip (v j) ≠ bip (v s) := (hadj_opp i j hadj).mp hAi
            by_cases hjs : j ≤ s
            · have hβ1_j := (hIH_on j hj hjs).2.1.2 hnotAj hc1
              exact beta_out_ne G v hv c s hg_def hij hadj (hβ1.trans hβ1_j.symm)
            · rw [← betaIdx_gt G v c s g (lt_of_not_ge hjs)] at hc1
              exact beta_out_ne G v hv c s hg_def hij hadj (hβ1.trans hc1.symm)
          have hc_ne0 : c (v i) ≠ 0 := fun hc0 => by
            have hβ0 := hp1.1 hAi hc0
            rw [hβ1] at hβ0
            exact absurd hβ0 (by decide)
          apply Fin.ext
          have h1 : (c (v i)).val ≤ 1 := hc_le1
          have h2 : (c (v i)).val ≠ 0 := fun h => hc_ne0 (Fin.ext h)
          change (c (v i)).val = 1
          omega
        · intro hnotAi hc1
          have hβ_le1 : betaIdx G v c s g i ≤ 1 := by
            rw [betaIdx_greedy_lt G v c s g hlt_s]
            apply minColor_le hS_β_ne
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
            rcases Finset.mem_image.mp hm with ⟨j, hj, hβ1⟩
            have hadj : G.Adj (v i) (v j) := (mem_outN.mp hj).2
            have hAj : bip (v j) = bip (v s) := by
              have := hadj_opp i j hadj
              tauto
            by_cases hjs : j ≤ s
            · have hc1_j := (hIH_on j hj hjs).2.1.1 hAj hβ1
              exact c.valid hadj (hc1.trans hc1_j.symm)
            · rw [betaIdx_gt G v c s g (lt_of_not_ge hjs)] at hβ1
              exact c.valid hadj (hc1.trans hβ1.symm)
          have hβ_ne0 : betaIdx G v c s g i ≠ 0 := fun hβ0 => by
            have hc0 := hp1.2 hnotAi hβ0
            rw [hc1] at hc0
            exact absurd hc0 (by decide)
          apply Fin.ext
          have h1 : (betaIdx G v c s g i).val ≤ 1 := hβ_le1
          have h2 : (betaIdx G v c s g i).val ≠ 0 := fun h => hβ_ne0 (Fin.ext h)
          change (betaIdx G v c s g i).val = 1
          omega
      have hp3_ne : (mAvail G v c s g i).Nonempty := by
        have hc2 : c (v i) ≤ 2 := by
          rw [hc_eq]
          exact (minColor_le_two_of_two_le_card hS_c_card).1
        have hβ2 : betaIdx G v c s g i ≤ 2 := by
          rw [betaIdx_greedy_lt G v c s g hlt_s]
          exact (minColor_le_two_of_two_le_card hS_β_card).1
        rcases fin4_le_two_cases _ (max_le hc2 hβ2) with hm0 | hm1 | hm2
        · have hc0 : c (v i) = 0 := Fin.le_zero_iff.mp (hm0 ▸ le_max_left _ _)
          refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩, hm0 ▸ le_rfl⟩⟩
          rcases Finset.mem_image.mp hm with ⟨j, hj, hμ0⟩
          have hadj : G.Adj (v i) (v j) := (mem_outN.mp hj).2
          by_cases hjs : j ≤ s
          · have hle_j := (hIH_on j hj hjs).2.2.1.2
            have hcj0 : c (v j) = 0 :=
              Fin.le_zero_iff.mp ((le_max_left _ _).trans (hle_j.trans (le_of_eq hμ0)))
            exact c.valid hadj (hc0.trans hcj0.symm)
          · rw [muIdx_ge G v c s g (lt_of_not_ge hjs).le] at hμ0
            exact c.valid hadj (hc0.trans hμ0.symm)
        · exact mAvail_nonempty_of_max1 G v hv c s g hlt_s hm1
        · refine mAvail_nonempty_of_23_witness G v hv c s g hg_def hgreedy hlt_s hm2 ?_
          by_cases hcard1 : (nIn G v s i).card ≤ 1
          · exact Or.inl hcard1
          · refine Or.inr ?_
            have hN_out0 : nOut G v s i = ∅ := by
              have hsum := nIn_nOut_cards G v hv hlt_s
              exact Finset.card_eq_zero.mp (by omega)
            have hout_eq_Nin : outN G v i = nIn G v s i := by
              rw [outN_eq_union G v hlt_s, hN_out0, Finset.union_empty]
            have hmax_c_or_β : c (v i) = 2 ∨ betaIdx G v c s g i = 2 := by
              rcases max_choice (c (v i)) (betaIdx G v c s g i) with h | h
              · exact Or.inl (h ▸ hm2)
              · exact Or.inr (h ▸ hm2)
            by_cases hAi : bip (v i) = bip (v s)
            · rcases hmax_c_or_β with hci2 | hβi2
              · have h1_not_S : (1 : Fin 4) ∉ Finset.univ \ (outN G v i).image (fun j => c (v j)) := by
                  intro h1S
                  have hle1 : c (v i) ≤ 1 := by rw [hc_eq]; exact minColor_le hS_c_ne h1S
                  rw [hci2] at hle1
                  exact absurd hle1 (by decide)
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_image] at h1_not_S
                rcases h1_not_S with ⟨j₁, hj₁_out, hcj₁⟩
                have hj₁_in : j₁ ∈ nIn G v s i := hout_eq_Nin ▸ hj₁_out
                have hjs : j₁ ≤ s := (Finset.mem_filter.mp hj₁_in).2.2.1
                have hadj : G.Adj (v i) (v j₁) := (Finset.mem_filter.mp hj₁_in).2.2.2
                have hnotAj : bip (v j₁) ≠ bip (v s) := (hadj_opp i j₁ hadj).mp hAi
                have hβj₁ : betaIdx G v c s g j₁ = 1 := (hIH_on j₁ hj₁_out hjs).2.1.2 hnotAj hcj₁
                have hμj₁ : muIdx G v c s g j₁ = 1 :=
                  ((hIH_on j₁ hj₁_out hjs).2.2.2 (hcj₁.trans hβj₁.symm)).trans hcj₁
                refine ⟨j₁, hj₁_in, ?_⟩
                rw [hμj₁]
                decide
              · have h0_not_S : (0 : Fin 4) ∉ Finset.univ \ (outN G v i).image (betaIdx G v c s g) := by
                  intro h0S
                  have h0 := (minColor_eq_zero_iff hS_β_ne).mpr h0S
                  rw [← betaIdx_greedy_lt G v c s g hlt_s, hβi2] at h0
                  exact absurd h0 (by decide)
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_image] at h0_not_S
                rcases h0_not_S with ⟨j₁, hj₁_out, hβj₁⟩
                have hj₁_in : j₁ ∈ nIn G v s i := hout_eq_Nin ▸ hj₁_out
                have hjs : j₁ ≤ s := (Finset.mem_filter.mp hj₁_in).2.2.1
                have hadj : G.Adj (v i) (v j₁) := (Finset.mem_filter.mp hj₁_in).2.2.2
                have hnotAj : bip (v j₁) ≠ bip (v s) := (hadj_opp i j₁ hadj).mp hAi
                have hcj₁ : c (v j₁) = 0 := (hIH_on j₁ hj₁_out hjs).1.2 hnotAj hβj₁
                have hμj₁ : muIdx G v c s g j₁ = 0 :=
                  ((hIH_on j₁ hj₁_out hjs).2.2.2 (hcj₁.trans hβj₁.symm)).trans hcj₁
                refine ⟨j₁, hj₁_in, ?_⟩
                rw [hμj₁]
                decide
            · rcases hmax_c_or_β with hci2 | hβi2
              · have h0_not_S : (0 : Fin 4) ∉ Finset.univ \ (outN G v i).image (fun j => c (v j)) := by
                  intro h0S
                  have h0 := (minColor_eq_zero_iff hS_c_ne).mpr h0S
                  rw [← hc_eq, hci2] at h0
                  exact absurd h0 (by decide)
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_image] at h0_not_S
                rcases h0_not_S with ⟨j₁, hj₁_out, hcj₁⟩
                have hj₁_in : j₁ ∈ nIn G v s i := hout_eq_Nin ▸ hj₁_out
                have hjs : j₁ ≤ s := (Finset.mem_filter.mp hj₁_in).2.2.1
                have hadj : G.Adj (v i) (v j₁) := (Finset.mem_filter.mp hj₁_in).2.2.2
                have hAj : bip (v j₁) = bip (v s) := by
                  have := hadj_opp i j₁ hadj
                  tauto
                have hβj₁ : betaIdx G v c s g j₁ = 0 := (hIH_on j₁ hj₁_out hjs).1.1 hAj hcj₁
                have hμj₁ : muIdx G v c s g j₁ = 0 :=
                  ((hIH_on j₁ hj₁_out hjs).2.2.2 (hcj₁.trans hβj₁.symm)).trans hcj₁
                refine ⟨j₁, hj₁_in, ?_⟩
                rw [hμj₁]
                decide
              · have h1_not_S : (1 : Fin 4) ∉ Finset.univ \ (outN G v i).image (betaIdx G v c s g) := by
                  intro h1S
                  have hle1 : betaIdx G v c s g i ≤ 1 := by
                    rw [betaIdx_greedy_lt G v c s g hlt_s]; exact minColor_le hS_β_ne h1S
                  rw [hβi2] at hle1
                  exact absurd hle1 (by decide)
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_image] at h1_not_S
                rcases h1_not_S with ⟨j₁, hj₁_out, hβj₁⟩
                have hj₁_in : j₁ ∈ nIn G v s i := hout_eq_Nin ▸ hj₁_out
                have hjs : j₁ ≤ s := (Finset.mem_filter.mp hj₁_in).2.2.1
                have hadj : G.Adj (v i) (v j₁) := (Finset.mem_filter.mp hj₁_in).2.2.2
                have hAj : bip (v j₁) = bip (v s) := by
                  have := hadj_opp i j₁ hadj
                  tauto
                have hcj₁ : c (v j₁) = 1 := (hIH_on j₁ hj₁_out hjs).2.1.1 hAj hβj₁
                have hμj₁ : muIdx G v c s g j₁ = 1 :=
                  ((hIH_on j₁ hj₁_out hjs).2.2.2 (hcj₁.trans hβj₁.symm)).trans hcj₁
                refine ⟨j₁, hj₁_in, ?_⟩
                rw [hμj₁]
                decide
      have hp3_le : max (c (v i)) (betaIdx G v c s g i) ≤ muIdx G v c s g i := by
        rw [muIdx_eq_lt G v c s g hlt_s]
        exact (Finset.mem_filter.mp (minColor_mem hp3_ne)).2
      have hp4 : c (v i) = betaIdx G v c s g i → muIdx G v c s g i = c (v i) := by
        intro hcb
        have hnotin : c (v i) ∉ (outN G v i).image (muIdx G v c s g) := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨j, hj, hμj⟩
          have hij : i < j := (mem_outN.mp hj).1
          have hadj : G.Adj (v i) (v j) := (mem_outN.mp hj).2
          have hjs : j ≤ s := by
            by_contra hnot
            rw [muIdx_ge G v c s g (lt_of_not_ge hnot).le] at hμj
            exact c.valid hadj hμj.symm
          have hle_j := (hIH_on j hj hjs).2.2.1.2
          have hcj_lt : c (v j) < c (v i) :=
            lt_of_le_of_ne ((le_max_left _ _).trans (hle_j.trans (le_of_eq hμj)))
              (fun h => c.valid hadj h.symm)
          have hβj_lt : betaIdx G v c s g j < c (v i) :=
            lt_of_le_of_ne ((le_max_right _ _).trans (hle_j.trans (le_of_eq hμj)))
              (fun h => beta_out_ne G v hv c s hg_def hij hadj (hcb.symm.trans h.symm))
          have hc_le2 : c (v i) ≤ 2 := by
            rw [hc_eq]
            exact (minColor_le_two_of_two_le_card hS_c_card).1
          rcases fin4_le_two_cases _ hc_le2 with h0 | h1 | h2
          · rw [h0] at hcj_lt
            exact absurd hcj_lt (Fin.not_lt_zero _)
          · rw [h1] at hcj_lt hβj_lt
            have hcj0 : c (v j) = 0 := Fin.ext (by change (c (v j)).val < 1 at hcj_lt; omega)
            have hβj0 : betaIdx G v c s g j = 0 := Fin.ext (by change (betaIdx G v c s g j).val < 1 at hβj_lt; omega)
            have hμj0 := ((hIH_on j hj hjs).2.2.2 (hcj0.trans hβj0.symm)).trans hcj0
            rw [hμj0, h1] at hμj
            exact absurd hμj (by decide)
          · exact branchB_hp4_col2 G v hv bip c s hgreedy hg_def hadj_opp hlt_s hj hjs hcb h2 hμj hIH_on
        have hmem_c : c (v i) ∈ mAvail G v c s g i := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotin⟩, ?_⟩
          rw [← hcb, max_self]
        have hle1 : muIdx G v c s g i ≤ c (v i) := by
          rw [muIdx_eq_lt G v c s g hlt_s]
          exact minColor_le hp3_ne hmem_c
        have hle2 : c (v i) ≤ muIdx G v c s g i := (le_max_left _ _).trans hp3_le
        exact le_antisymm hle1 hle2
      exact ⟨hp1, hp2, ⟨fun _ => hp3_ne, hp3_le⟩, hp4⟩

private lemma stage_step {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (hv : ∀ i : Fin n, (outN G v i).card ≤ 2) (bip : G.Coloring (Fin 2))
    (t : ℕ) (ht : t < n) (c : G.Coloring (Fin 4))
    (hgreedy : ∀ i : Fin n, i.val < t → isGreedyAt G v c i) :
    ∃ (c' : G.Coloring (Fin 4)) (p : (recoloringGraph G 4).Walk c c'),
      p.length ≤ 2 * t + 1 ∧ ∀ i : Fin n, i.val < t + 1 → isGreedyAt G v c' i := by
  let s : Fin n := ⟨t, ht⟩
  let S_s : Finset (Fin 4) := Finset.univ \ (outN G v s).image (fun j => c (v j))
  have hS_s_card : 2 ≤ S_s.card :=
    card_fin4_sdiff_ge ((Finset.card_image_le).trans (hv s))
  have hS_s_ne : S_s.Nonempty := Finset.card_pos.mp (by omega)
  let g : Fin 4 := minColor S_s
  have hcs_mem : c (v s) ∈ S_s := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
    rcases Finset.mem_image.mp hm with ⟨j, hj, hcj⟩
    exact c.valid (mem_outN.mp hj).2 hcj.symm
  have hg_le_cs : g ≤ c (v s) := minColor_le hS_s_ne hcs_mem
  by_cases hcs_eq_g : c (v s) = g
  · refine ⟨c, SimpleGraph.Walk.nil, Nat.zero_le _, ?_⟩
    intro i hi
    by_cases his : i.val < t
    · exact hgreedy i his
    · have his_eq : i = s := Fin.ext (by change i.val = t; omega)
      subst his_eq
      exact hcs_eq_g
  have hgreedy_s : ∀ i : Fin n, i < s → isGreedyAt G v c i :=
    fun i his => hgreedy i his
  have hmain_bound : ∀ i : Fin n, i ≤ s →
      (i < s → (mAvail G v c s g i).Nonempty) ∧ max (c (v i)) (betaIdx G v c s g i) ≤ muIdx G v c s g i := by
    intro i his
    by_cases hg0 : g = 0
    · exact (branchB_ind G v hv bip c s hgreedy_s rfl hcs_eq_g hg_le_cs hg0 (s.val - i.val) i his rfl).2.2.1
    · exact (branchA_ind G v hv c s hgreedy_s rfl hcs_eq_g hg_le_cs hg0 (s.val - i.val) i his rfl).2.1
  have hβ_valid : ∀ {x y : Fin n}, G.Adj x y →
      betaIdx G v c s g (v.symm x) ≠ betaIdx G v c s g (v.symm y) := by
    intro x y hadj
    let i := v.symm x
    let j := v.symm y
    have hadj_ij : G.Adj (v i) (v j) := by simpa [i, j] using hadj
    have hne_ij : i ≠ j := fun h => G.ne_of_adj hadj
      (by rw [← v.apply_symm_apply x, ← v.apply_symm_apply y]; exact congrArg v h)
    rcases lt_or_gt_of_ne hne_ij with hlt | hgt
    · exact beta_out_ne G v hv c s rfl hlt hadj_ij
    · exact (beta_out_ne G v hv c s rfl hgt hadj_ij.symm).symm
  let c_β : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk (fun x => betaIdx G v c s g (v.symm x)) hβ_valid
  have hcβ_apply : ∀ i : Fin n, c_β (v i) = betaIdx G v c s g i := fun i => by
    change betaIdx G v c s g (v.symm (v i)) = betaIdx G v c s g i
    rw [v.symm_apply_apply]
  have hμ_out_ne : ∀ i j : Fin n, i < j → G.Adj (v i) (v j) →
      muIdx G v c s g i ≠ muIdx G v c s g j := by
    intro i j hij hadj
    by_cases his : i < s
    · have hne : (mAvail G v c s g i).Nonempty := (hmain_bound i his.le).1 his
      have hmem : muIdx G v c s g i ∈ mAvail G v c s g i := by
        rw [muIdx_eq_lt G v c s g his]
        exact minColor_mem hne
      have hnotin : muIdx G v c s g i ∉ (outN G v i).image (muIdx G v c s g) :=
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).2
      intro heq
      exact hnotin (Finset.mem_image.mpr ⟨j, mem_outN.mpr ⟨hij, hadj⟩, heq.symm⟩)
    · have hsi : s ≤ i := le_of_not_gt his
      have hsj : s ≤ j := le_trans hsi hij.le
      rw [muIdx_ge G v c s g hsi, muIdx_ge G v c s g hsj]
      exact c.valid hadj
  have hμ_valid : ∀ {x y : Fin n}, G.Adj x y →
      muIdx G v c s g (v.symm x) ≠ muIdx G v c s g (v.symm y) := by
    intro x y hadj
    let i := v.symm x
    let j := v.symm y
    have hadj_ij : G.Adj (v i) (v j) := by simpa [i, j] using hadj
    have hne_ij : i ≠ j := fun h => G.ne_of_adj hadj
      (by rw [← v.apply_symm_apply x, ← v.apply_symm_apply y]; exact congrArg v h)
    rcases lt_or_gt_of_ne hne_ij with hlt | hgt
    · exact hμ_out_ne i j hlt hadj_ij
    · exact (hμ_out_ne j i hgt hadj_ij.symm).symm
  let c_μ : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk (fun x => muIdx G v c s g (v.symm x)) hμ_valid
  have hcμ_apply : ∀ i : Fin n, c_μ (v i) = muIdx G v c s g i := fun i => by
    change muIdx G v c s g (v.symm (v i)) = muIdx G v c s g i
    rw [v.symm_apply_apply]
  have hc_le_cμ : ∀ x : Fin n, c x ≤ c_μ x := by
    intro x
    have hx : x = v (v.symm x) := (v.apply_symm_apply x).symm
    rw [hx, hcμ_apply]
    let i := v.symm x
    by_cases his : i ≤ s
    · exact (le_max_left _ _).trans (hmain_bound i his).2
    · rw [muIdx_ge G v c s g (le_of_not_ge his)]
  have hcβ_le_cμ : ∀ x : Fin n, c_β x ≤ c_μ x := by
    intro x
    have hx : x = v (v.symm x) := (v.apply_symm_apply x).symm
    rw [hx, hcβ_apply, hcμ_apply]
    let i := v.symm x
    by_cases his : i ≤ s
    · exact (le_max_right _ _).trans (hmain_bound i his).2
    · have hsi : s < i := lt_of_not_ge his
      rw [betaIdx_gt G v c s g hsi, muIdx_ge G v c s g hsi.le]
  rcases upper_majorant_walk G c c_μ hc_le_cμ with ⟨p₁, hlen₁⟩
  rcases upper_majorant_walk G c_β c_μ hcβ_le_cμ with ⟨p₂, hlen₂⟩
  have hD₁_sub : Finset.univ.filter (fun x : Fin n => c x ≠ c_μ x) ⊆
      (Finset.range t).image (fun k : ℕ => if hk : k < n then v ⟨k, hk⟩ else v s) := by
    intro x hx
    have hne : c x ≠ c_μ x := (Finset.mem_filter.mp hx).2
    let i := v.symm x
    have hix : v i = x := v.apply_symm_apply x
    have his : i < s := by
      by_contra hnot
      have hsi : s ≤ i := le_of_not_gt hnot
      apply hne
      rw [← hix, hcμ_apply, muIdx_ge G v c s g hsi]
    refine Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr his, ?_⟩
    rw [dif_pos i.isLt]
    exact hix
  have hD₂_sub : Finset.univ.filter (fun x : Fin n => c_β x ≠ c_μ x) ⊆
      (Finset.range (t + 1)).image (fun k : ℕ => if hk : k < n then v ⟨k, hk⟩ else v s) := by
    intro x hx
    have hne : c_β x ≠ c_μ x := (Finset.mem_filter.mp hx).2
    let i := v.symm x
    have hix : v i = x := v.apply_symm_apply x
    have his : i ≤ s := by
      by_contra hnot
      have hsi : s < i := lt_of_not_ge hnot
      apply hne
      rw [← hix, hcβ_apply, hcμ_apply, betaIdx_gt G v c s g hsi, muIdx_ge G v c s g hsi.le]
    have hilt : i.val < t + 1 := by
      have : i.val ≤ s.val := his
      dsimp only [s] at this
      omega
    refine Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr hilt, ?_⟩
    rw [dif_pos i.isLt]
    exact hix
  have hlen₁_le : p₁.length ≤ t := by
    calc p₁.length ≤ (Finset.univ.filter (fun x : Fin n => c x ≠ c_μ x)).card := hlen₁
      _ ≤ ((Finset.range t).image (fun k : ℕ => if hk : k < n then v ⟨k, hk⟩ else v s)).card :=
        Finset.card_le_card hD₁_sub
      _ ≤ (Finset.range t).card := Finset.card_image_le
      _ = t := Finset.card_range t
  have hlen₂_le : p₂.length ≤ t + 1 := by
    calc p₂.length ≤ (Finset.univ.filter (fun x : Fin n => c_β x ≠ c_μ x)).card := hlen₂
      _ ≤ ((Finset.range (t + 1)).image (fun k : ℕ => if hk : k < n then v ⟨k, hk⟩ else v s)).card :=
        Finset.card_le_card hD₂_sub
      _ ≤ (Finset.range (t + 1)).card := Finset.card_image_le
      _ = t + 1 := Finset.card_range (t + 1)
  refine ⟨c_β, p₁.append p₂.reverse, ?_, ?_⟩
  · rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega
  · intro i hi
    have his : i ≤ s := by
      change i.val ≤ s.val
      dsimp only [s]
      omega
    dsimp only [isGreedyAt]
    rw [hcβ_apply i]
    have himg : (outN G v i).image (fun j => c_β (v j)) = (outN G v i).image (betaIdx G v c s g) := by
      ext col
      simp only [Finset.mem_image, hcβ_apply]
    rw [himg]
    exact betaIdx_greedy_le G v c s rfl his

private lemma to_greedy_all {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (hv : ∀ i : Fin n, (outN G v i).card ≤ 2) (bip : G.Coloring (Fin 2))
    (a : G.Coloring (Fin 4)) :
    ∀ t : ℕ, t ≤ n →
      ∃ (c : G.Coloring (Fin 4)) (p : (recoloringGraph G 4).Walk a c),
        p.length ≤ t ^ 2 ∧ ∀ i : Fin n, i.val < t → isGreedyAt G v c i := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨a, SimpleGraph.Walk.nil, le_rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk1
    rcases ih (by omega) with ⟨c_k, p_k, hlen_k, hgreedy_k⟩
    rcases stage_step G v hv bip k hk1 c_k hgreedy_k with ⟨c_nxt, p_step, hlen_step, hgreedy_nxt⟩
    refine ⟨c_nxt, p_k.append p_step, ?_, hgreedy_nxt⟩
    rw [SimpleGraph.Walk.length_append]
    nlinarith

private lemma greedy_all_unique {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n)
    (c₁ c₂ : G.Coloring (Fin 4))
    (h1 : ∀ i : Fin n, isGreedyAt G v c₁ i)
    (h2 : ∀ i : Fin n, isGreedyAt G v c₂ i) : c₁ = c₂ := by
  have hind : ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.val = d → c₁ (v i) = c₂ (v i) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i hd
      have himg : (outN G v i).image (fun j => c₁ (v j)) = (outN G v i).image (fun j => c₂ (v j)) := by
        ext col
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hij : i.val < j.val := (mem_outN.mp hj).1
          have hj_lt : j.val < n := j.isLt
          exact ⟨j, hj, (ih (n - 1 - j.val) (by omega) j rfl).symm⟩
        · rintro ⟨j, hj, rfl⟩
          have hij : i.val < j.val := (mem_outN.mp hj).1
          have hj_lt : j.val < n := j.isLt
          exact ⟨j, hj, ih (n - 1 - j.val) (by omega) j rfl⟩
      have h_1 := h1 i
      have h_2 := h2 i
      dsimp only [isGreedyAt] at h_1 h_2
      rw [h_1, h_2, himg]
  apply RelHom.ext
  intro x
  have hx : x = v (v.symm x) := (v.apply_symm_apply x).symm
  rw [hx]
  exact hind (n - 1 - (v.symm x).val) (v.symm x) rfl

end CerecedaBipartiteTwoDegenerate

theorem OMA.solution :
    OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H1_R1.H1 := by
  classical
  refine ⟨2, by omega, fun n G hdeg hcol a b => ?_⟩
  rcases hcol with ⟨bip⟩
  rcases exists_peeling_order_two n G hdeg with ⟨v, hv⟩
  rcases to_greedy_all G v hv bip a n le_rfl with ⟨ca, pa, hlena, hga⟩
  rcases to_greedy_all G v hv bip b n le_rfl with ⟨cb, pb, hlenb, hgb⟩
  have hca : ∀ i : Fin n, isGreedyAt G v ca i := fun i => hga i i.isLt
  have hcb : ∀ i : Fin n, isGreedyAt G v cb i := fun i => hgb i i.isLt
  have heq : ca = cb := greedy_all_unique G v ca cb hca hcb
  let pb' : (OMA.S_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr.recoloringGraph G 4).Walk b ca :=
    pb.copy rfl heq.symm
  let pab := pa.append pb'.reverse
  have hlen : pab.length ≤ 2 * n ^ 2 := by
    dsimp only [pab, pb']
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_copy]
    omega
  exact le_trans (SimpleGraph.edist_le pab) (Nat.cast_le.mpr hlen)
