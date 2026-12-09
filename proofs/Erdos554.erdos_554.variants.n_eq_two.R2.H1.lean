import OMAReductions.R_Erdos554_erdos_554_variants_n_eq_two_R2

-- Proof of Erdos554.erdos_554.variants.n_eq_two.R2.H1: R_k(C_5) <= 7^k * k^(k/2) eventually.
-- Standalone specialization of Axenovich-Cames van Batenburg-Janzer-Michel-Rundstrom (arXiv:2510.17981)
-- to C_5 (l = 2): both distance-1 and distance-2 shells around any vertex in a C_5-free graph are P_4-free,
-- hence 3-colorable (giving a 6-coloring of the radius-2 ball), and the vertex-weighting induction
-- w_U(x) = (6 * sqrt k)^(-d_U(x)) proves w_U(U) <= 1, yielding R_k(C_5) <= 6^k * k^(k/2) + 1 <= 7^k * k^(k/2).

namespace OMA554H1
open SimpleGraph Filter

/-! ### 1. Building a `cycleGraph 5` copy from five distinct vertices -/

lemma cycle5_isContained_of_five {V : Type*} {G : SimpleGraph V}
    {a0 a1 a2 a3 a4 : V}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4)
    (e01 : G.Adj a0 a1) (e12 : G.Adj a1 a2) (e23 : G.Adj a2 a3)
    (e34 : G.Adj a3 a4) (e40 : G.Adj a4 a0) :
    (cycleGraph 5).IsContained G := by
  let f : Fin 5 → V := ![a0, a1, a2, a3, a4]
  let hhom : (cycleGraph 5) →g G :=
    { toFun := f
      map_rel' := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          first
          | exact absurd hij (by decide)
          | (dsimp [f]; first
              | exact e01 | exact e01.symm | exact e12 | exact e12.symm
              | exact e23 | exact e23.symm | exact e34 | exact e34.symm
              | exact e40 | exact e40.symm) }
  have hinj : Function.Injective hhom := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [hhom, f] at hij
    all_goals first
      | rfl
      | exact (h01 hij).elim | exact (h01 hij.symm).elim
      | exact (h02 hij).elim | exact (h02 hij.symm).elim
      | exact (h03 hij).elim | exact (h03 hij.symm).elim
      | exact (h04 hij).elim | exact (h04 hij.symm).elim
      | exact (h12 hij).elim | exact (h12 hij.symm).elim
      | exact (h13 hij).elim | exact (h13 hij.symm).elim
      | exact (h14 hij).elim | exact (h14 hij.symm).elim
      | exact (h23 hij).elim | exact (h23 hij.symm).elim
      | exact (h24 hij).elim | exact (h24 hij.symm).elim
      | exact (h34 hij).elim | exact (h34 hij.symm).elim
  exact ⟨hhom.toCopy hinj⟩

/-! ### 2. Every finite `P₄`-free graph is 3-colorable -/

def NoP4 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    G.Adj a b → G.Adj b c → G.Adj c d → False

lemma exists_deg_le_two_of_no_P4 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : NoP4 G) :
    ∃ v : V, G.degree v ≤ 2 := by
  by_contra hall
  push Not at hall
  let a : V := Classical.arbitrary V
  have ha_deg : 3 ≤ (G.neighborFinset a).card := by
    rw [card_neighborFinset_eq_degree]; exact hall a
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a).card)
  have hab : G.Adj a b := (mem_neighborFinset _ _ _).mp hb
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hb_deg : 3 ≤ (G.neighborFinset b).card := by
    rw [card_neighborFinset_eq_degree]; exact hall b
  have hpos_b : 0 < ((G.neighborFinset b).erase a).card := by
    have := Finset.card_erase_le (s := G.neighborFinset b) (a := a)
    have hge : (G.neighborFinset b).card - 1 ≤ ((G.neighborFinset b).erase a).card :=
      Finset.pred_card_le_card_erase
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos_b
  have hne_ca : c ≠ a := (Finset.mem_erase.mp hc).1
  have hbc : G.Adj b c := (mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hc).2
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hc_deg : 3 ≤ (G.neighborFinset c).card := by
    rw [card_neighborFinset_eq_degree]; exact hall c
  have hpos_c : 0 < (((G.neighborFinset c).erase a).erase b).card := by
    have h1 : (G.neighborFinset c).card - 1 ≤ ((G.neighborFinset c).erase a).card :=
      Finset.pred_card_le_card_erase
    have h2 : ((G.neighborFinset c).erase a).card - 1 ≤ (((G.neighborFinset c).erase a).erase b).card :=
      Finset.pred_card_le_card_erase
    omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos_c
  have hne_db : d ≠ b := (Finset.mem_erase.mp hd).1
  have hd' := (Finset.mem_erase.mp hd).2
  have hne_da : d ≠ a := (Finset.mem_erase.mp hd').1
  have hcd : G.Adj c d := (mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hd').2
  have hne_cd : c ≠ d := G.ne_of_adj hcd
  exact h a b c d hne_ab hne_ca.symm hne_da.symm hne_bc hne_db.symm hne_cd hab hbc hcd

lemma three_colorable_of_no_P4 : ∀ (N : ℕ) (V : Type*) [Fintype V] [DecidableEq V],
    Fintype.card V = N → ∀ (G : SimpleGraph V) [DecidableRel G.Adj], NoP4 G →
    ∃ f : V → Fin 3, ∀ x y : V, G.Adj x y → f x ≠ f y := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro V _ _ hN G _ hno
    classical
    by_cases hN0 : N = 0
    · subst hN0
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp hN
      exact ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
    have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    have : Nonempty V := Fintype.card_pos_iff.mp (hN.symm ▸ hNpos)
    obtain ⟨v, hv⟩ := exists_deg_le_two_of_no_P4 G hno
    let V' := {x : V // x ≠ v}
    have hcard' : Fintype.card V' = N - 1 := by
      rw [Fintype.card_subtype_compl, hN]
      simp
    let G' : SimpleGraph V' := G.comap Subtype.val
    have hno' : NoP4 G' := fun a b c d h1 h2 h3 h4 h5 h6 e1 e2 e3 =>
      hno a.1 b.1 c.1 d.1
        (fun h => h1 (Subtype.ext h)) (fun h => h2 (Subtype.ext h)) (fun h => h3 (Subtype.ext h))
        (fun h => h4 (Subtype.ext h)) (fun h => h5 (Subtype.ext h)) (fun h => h6 (Subtype.ext h))
        e1 e2 e3
    obtain ⟨f', hf'⟩ := ih (N - 1) (by omega) V' hcard' G' hno'
    let used : Finset (Fin 3) :=
      (G.neighborFinset v).attach.image fun x =>
        f' ⟨x.1, (G.ne_of_adj ((mem_neighborFinset _ _ _).mp x.2)).symm⟩
    have hused_lt : used.card < (Finset.univ : Finset (Fin 3)).card := by
      calc used.card ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
        _ = (G.neighborFinset v).card := Finset.card_attach
        _ = G.degree v := card_neighborFinset_eq_degree G v
        _ ≤ 2 := hv
        _ < 3 := by decide
        _ = (Finset.univ : Finset (Fin 3)).card := rfl
    obtain ⟨c0, _, hc0⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    let f : V → Fin 3 := fun x => if hx : x = v then c0 else f' ⟨x, hx⟩
    refine ⟨f, fun x y hxy => ?_⟩
    by_cases hx : x = v
    · subst hx
      have hy : y ≠ x := (G.ne_of_adj hxy).symm
      simp only [f, ↓reduceDIte, hy]
      intro heq
      apply hc0
      refine Finset.mem_image.mpr ⟨⟨y, (mem_neighborFinset _ _ _).mpr hxy⟩, Finset.mem_attach _ _, heq.symm⟩
    · by_cases hy : y = v
      · subst hy
        simp only [f, hx, ↓reduceDIte]
        intro heq
        apply hc0
        refine Finset.mem_image.mpr ⟨⟨x, (mem_neighborFinset _ _ _).mpr hxy.symm⟩, Finset.mem_attach _ _, heq⟩
      · simp only [f, hx, hy, ↓reduceDIte]
        exact hf' ⟨x, hx⟩ ⟨y, hy⟩ hxy

/-! ### 3. Radius-2 ball of a `C₅`-free graph is 6-colorable -/

lemma ball2_six_colorable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : ¬ (cycleGraph 5).IsContained G) (v : V) :
    let B : Finset V := Finset.univ.filter fun x =>
      x = v ∨ G.Adj v x ∨ ∃ u : V, G.Adj v u ∧ G.Adj u x
    ∃ f : V → Fin 6, ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → f x ≠ f y := by
  classical
  intro B
  let L1 : Finset V := Finset.univ.filter fun x => G.Adj v x
  let L2 : Finset V := Finset.univ.filter fun x => x ≠ v ∧ ¬ G.Adj v x ∧ ∃ u : V, G.Adj v u ∧ G.Adj u x
  have hno1 : NoP4 (G.comap (Subtype.val : L1 → V)) := by
    intro a b c d hab hac had hbc hbd hcd e1 e2 e3
    have ha : G.Adj v a.1 := (Finset.mem_filter.mp a.2).2
    have hb : G.Adj v b.1 := (Finset.mem_filter.mp b.2).2
    have hc : G.Adj v c.1 := (Finset.mem_filter.mp c.2).2
    have hd : G.Adj v d.1 := (Finset.mem_filter.mp d.2).2
    exact hfree (cycle5_isContained_of_five
      (G.ne_of_adj ha) (G.ne_of_adj hb) (G.ne_of_adj hc) (G.ne_of_adj hd)
      (fun h => hab (Subtype.ext h)) (fun h => hac (Subtype.ext h)) (fun h => had (Subtype.ext h))
      (fun h => hbc (Subtype.ext h)) (fun h => hbd (Subtype.ext h)) (fun h => hcd (Subtype.ext h))
      ha e1 e2 e3 hd.symm)
  have hno2 : NoP4 (G.comap (Subtype.val : L2 → V)) := by
    intro a b c d hab hac had hbc hbd hcd e1 e2 e3
    have ha := (Finset.mem_filter.mp a.2).2
    have hb := (Finset.mem_filter.mp b.2).2
    have hc := (Finset.mem_filter.mp c.2).2
    have hd := (Finset.mem_filter.mp d.2).2
    obtain ⟨ua, hva, hua⟩ := ha.2.2
    obtain ⟨ub, hvb, hub⟩ := hb.2.2
    obtain ⟨uc, hvc, huc⟩ := hc.2.2
    obtain ⟨ud, hvd, hud⟩ := hd.2.2
    have hsame : ∀ x y : L2, G.Adj x.1 y.1 → ∀ ux uy : V,
        G.Adj v ux → G.Adj ux x.1 → G.Adj v uy → G.Adj uy y.1 → ux = uy := by
      intro x y hxy ux uy hvx hux hvy huy
      by_contra hne
      have hx := (Finset.mem_filter.mp x.2).2
      have hy := (Finset.mem_filter.mp y.2).2
      have hxne : x.1 ≠ y.1 := G.ne_of_adj hxy
      have huxx : ux ≠ x.1 := fun h => hx.2.1 (h ▸ hvx)
      have huxy : ux ≠ y.1 := fun h => hy.2.1 (h ▸ hvx)
      have huyx : uy ≠ x.1 := fun h => hx.2.1 (h ▸ hvy)
      have huyy : uy ≠ y.1 := fun h => hy.2.1 (h ▸ hvy)
      exact hfree (cycle5_isContained_of_five
        (G.ne_of_adj hvx) hx.1.symm hy.1.symm (G.ne_of_adj hvy)
        huxx huxy hne hxne huyx.symm huyy.symm
        hvx hux hxy huy.symm hvy.symm)
    have h1 : ua = ub := hsame a b e1 ua ub hva hua hvb hub
    have h2 : ub = uc := hsame b c e2 ub uc hvb hub hvc huc
    have h3 : uc = ud := hsame c d e3 uc ud hvc huc hvd hud
    have huda : G.Adj ua d.1 := (h1.trans (h2.trans h3)) ▸ hud
    have hu_a : ua ≠ a.1 := fun h => ha.2.1 (h ▸ hva)
    have hu_b : ua ≠ b.1 := fun h => hb.2.1 (h ▸ hva)
    have hu_c : ua ≠ c.1 := fun h => hc.2.1 (h ▸ hva)
    have hu_d : ua ≠ d.1 := fun h => hd.2.1 (h ▸ hva)
    exact hfree (cycle5_isContained_of_five
      hu_a hu_b hu_c hu_d
      (fun h => hab (Subtype.ext h)) (fun h => hac (Subtype.ext h)) (fun h => had (Subtype.ext h))
      (fun h => hbc (Subtype.ext h)) (fun h => hbd (Subtype.ext h)) (fun h => hcd (Subtype.ext h))
      hua e1 e2 e3 huda.symm)
  obtain ⟨f1, hf1⟩ := three_colorable_of_no_P4 (Fintype.card L1) L1 rfl _ hno1
  obtain ⟨f2, hf2⟩ := three_colorable_of_no_P4 (Fintype.card L2) L2 rfl _ hno2
  let f : V → Fin 6 := fun x =>
    if h1 : x ∈ L1 then ⟨(f1 ⟨x, h1⟩).val, by omega⟩
    else if h2 : x ∈ L2 then ⟨3 + (f2 ⟨x, h2⟩).val, by omega⟩
    else 3
  refine ⟨f, fun x hx y hy hxy => ?_⟩
  by_cases hx1 : x ∈ L1
  · by_cases hy1 : y ∈ L1
    · simp only [f, hx1, hy1, ↓reduceDIte]
      intro heq
      have hv := congrArg Fin.val heq
      dsimp at hv
      exact hf1 ⟨x, hx1⟩ ⟨y, hy1⟩ hxy (Fin.ext hv)
    · by_cases hy2 : y ∈ L2
      · simp only [f, hx1, hy1, hy2, ↓reduceDIte]
        intro heq
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
      · simp only [f, hx1, hy1, hy2, ↓reduceDIte]
        intro heq
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
  · by_cases hy1 : y ∈ L1
    · by_cases hx2 : x ∈ L2
      · simp only [f, hx1, hx2, hy1, ↓reduceDIte]
        intro heq
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
      · simp only [f, hx1, hx2, hy1, ↓reduceDIte]
        intro heq
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
    · by_cases hx2 : x ∈ L2
      · by_cases hy2 : y ∈ L2
        · simp only [f, hx1, hx2, hy1, hy2, ↓reduceDIte]
          intro heq
          have hv := congrArg Fin.val heq
          dsimp at hv
          exact hf2 ⟨x, hx2⟩ ⟨y, hy2⟩ hxy (Fin.ext (by omega))
        · exfalso
          have hyB := (Finset.mem_filter.mp hy).2
          have hy_eq : y = v := by
            rcases hyB with rfl | hadj | hex
            · rfl
            · exact (hy1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)).elim
            · by_contra hne
              have hnadj : ¬ G.Adj v y := fun h => hy1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              exact hy2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hnadj, hex⟩)
          subst hy_eq
          exact (Finset.mem_filter.mp hx2).2.2.1 hxy.symm
      · exfalso
        have hxB := (Finset.mem_filter.mp hx).2
        have hx_eq : x = v := by
          rcases hxB with rfl | hadj | hex
          · rfl
          · exact (hx1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)).elim
          · by_contra hne
            have hnadj : ¬ G.Adj v x := fun h => hx1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            exact hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hnadj, hex⟩)
        subst hx_eq
        exact hy1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)

/-! ### 4. ACJMR weighting lemma for `C₅`-free `k`-edge-colorings -/

lemma copy_comap_subtype {V : Type*} {G : SimpleGraph V} {H : SimpleGraph (Fin 5)}
    (U : Finset V) (h : H.IsContained (G.comap (Subtype.val : U → V))) :
    H.IsContained G := by
  rcases h with ⟨cp⟩
  let incl : G.comap (Subtype.val : U → V) →g G := ⟨Subtype.val, fun h => h⟩
  exact ⟨(incl.comp cp.toHom).toCopy (Subtype.val_injective.comp cp.injective')⟩

lemma weight_sum_le_one {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 1 ≤ k)
    (C : TopEdgeLabeling V (Fin k))
    (hfree : ∀ c : Fin k, ¬ (cycleGraph 5).IsContained (C.labelGraph c)) :
    let M : ℝ := 6 * Real.sqrt (k : ℝ)
    let cols : Finset V → V → Finset (Fin k) := fun U x =>
      Finset.univ.filter fun c => ∃ y ∈ U, (C.labelGraph c).Adj x y
    let w : Finset V → V → ℝ := fun U x => (M ^ (cols U x).card)⁻¹
    ∀ (n : ℕ) (U : Finset V), U.card = n → (∑ x ∈ U, w U x) ≤ 1 := by
  classical
  intro M cols w n
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hM_pos : (0 : ℝ) < M := by dsimp [M]; positivity
  have hM_ge1 : (1 : ℝ) ≤ M := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
    dsimp [M]; linarith
  have hw_nonneg : ∀ U x, (0 : ℝ) ≤ w U x := fun U x => by dsimp [w]; positivity
  have hw_mono : ∀ {U W : Finset V}, W ⊆ U → ∀ x, w U x ≤ w W x := by
    intro U W hsub x
    have hcs : cols W x ⊆ cols U x := by
      intro c hc
      simp only [cols, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rcases hc with ⟨y, hyW, hadj⟩
      exact ⟨y, hsub hyW, hadj⟩
    have hle : (cols W x).card ≤ (cols U x).card := Finset.card_le_card hcs
    have hpow : M ^ (cols W x).card ≤ M ^ (cols U x).card := pow_le_pow_right₀ hM_ge1 hle
    exact inv_anti₀ (pow_pos hM_pos _) hpow
  have hw_drop : ∀ {U W : Finset V} {x : V} {c : Fin k},
      W ⊆ U → c ∈ cols U x → c ∉ cols W x → M * w U x ≤ w W x := by
    intro U W x c hsub hcU hcW
    have hcs : cols W x ⊆ (cols U x).erase c := by
      intro c' hc'
      refine Finset.mem_erase.mpr ⟨fun heq => hcW (heq ▸ hc'), ?_⟩
      simp only [cols, Finset.mem_filter, Finset.mem_univ, true_and] at hc' ⊢
      rcases hc' with ⟨y, hyW, hadj⟩
      exact ⟨y, hsub hyW, hadj⟩
    have hcard : (cols W x).card + 1 ≤ (cols U x).card := by
      have h1 := Finset.card_le_card hcs
      have h2 := Finset.card_erase_add_one hcU
      omega
    have hpow : M * M ^ (cols W x).card ≤ M ^ (cols U x).card := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hM_ge1 hcard
    dsimp [w]
    rw [mul_inv_le_iff₀ (pow_pos hM_pos _)]
    have hinv : M * (M ^ (cols W x).card)⁻¹ * M ^ (cols W x).card = M := by
      have hne : M ^ (cols W x).card ≠ 0 := ne_of_gt (pow_pos hM_pos _)
      field_simp
    calc M = M * (M ^ (cols W x).card)⁻¹ * M ^ (cols W x).card := hinv.symm
      _ = (M ^ (cols W x).card)⁻¹ * (M * M ^ (cols W x).card) := by ring
      _ ≤ (M ^ (cols W x).card)⁻¹ * M ^ (cols U x).card :=
          mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (pow_pos hM_pos _).le)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hUn
    by_cases hn0 : n = 0
    · subst hn0
      have hU : U = ∅ := Finset.card_eq_zero.mp hUn
      subst hU; simp
    by_cases hn1 : n = 1
    · subst hn1
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hUn
      have hce : cols {v} v = ∅ := by
        ext c
        simp only [cols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_exists, not_and]
        intro y hy hadj
        subst hy
        exact (C.labelGraph c).loopless.irrefl _ hadj
      simp [w, hce]
    have hn2 : 2 ≤ n := by omega
    by_contra hgt
    push Not at hgt
    obtain ⟨v, hvU⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    obtain ⟨u0, hu0U, hu0_ne⟩ := Finset.exists_mem_ne (by omega : 1 < U.card) v
    have hcol_ne : (cols U v).Nonempty := by
      let c0 := C.get v u0 hu0_ne.symm
      refine ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u0, hu0U, ?_⟩⟩
      exact (TopEdgeLabeling.labelGraph_adj v u0).mpr ⟨hu0_ne.symm, rfl⟩
    let A : Fin k → Finset V := fun c =>
      U.filter fun x => x = v ∨ (C.labelGraph c).Adj v x
    let B : Fin k → Finset V := fun c =>
      U.filter fun x => x = v ∨ (C.labelGraph c).Adj v x ∨
        ∃ u ∈ U, (C.labelGraph c).Adj v u ∧ (C.labelGraph c).Adj u x
    have hA_bound : ∀ c ∈ cols U v, (∑ x ∈ A c, w U x) < 1 / (k : ℝ) := by
      intro c hc
      have hfreeU : ¬ (cycleGraph 5).IsContained ((C.labelGraph c).comap (Subtype.val : U → V)) :=
        fun h => hfree c (copy_comap_subtype U h)
      obtain ⟨f, hf⟩ := ball2_six_colorable ((C.labelGraph c).comap (Subtype.val : U → V)) hfreeU ⟨v, hvU⟩
      have hmemB : ∀ x, x ∈ B c → ∃ hx : x ∈ U,
          (⟨x, hx⟩ : U) ∈ Finset.univ.filter (fun z : U =>
            z = ⟨v, hvU⟩ ∨ ((C.labelGraph c).comap Subtype.val).Adj ⟨v, hvU⟩ z ∨
              ∃ u : U, ((C.labelGraph c).comap Subtype.val).Adj ⟨v, hvU⟩ u ∧
                ((C.labelGraph c).comap Subtype.val).Adj u z) := by
        intro x hxB
        have hxU : x ∈ U := (Finset.mem_filter.mp hxB).1
        refine ⟨hxU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rcases (Finset.mem_filter.mp hxB).2 with rfl | h1 | ⟨u, huU, h1, h2⟩
        · left; rfl
        · right; left; exact h1
        · right; right; exact ⟨⟨u, huU⟩, h1, h2⟩
      -- Every x in B c has a color-c edge inside U
      obtain ⟨u_nb, hu_nbU, hvu_nb⟩ := (Finset.mem_filter.mp hc).2
      have hBc_col : ∀ x ∈ B c, c ∈ cols U x := by
        intro x hxB
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases (Finset.mem_filter.mp hxB).2 with rfl | h1 | ⟨u, huU, _, h2⟩
        · exact ⟨u_nb, hu_nbU, hvu_nb⟩
        · exact ⟨v, hvU, h1.symm⟩
        · exact ⟨u, huU, h2.symm⟩
      have hcol_prop : ∀ x ∈ B c, ∀ y ∈ B c, (C.labelGraph c).Adj x y →
          ∀ (hx : x ∈ U) (hy : y ∈ U), f ⟨x, hx⟩ ≠ f ⟨y, hy⟩ := by
        intro x hxB y hyB hxy hx hy
        obtain ⟨_, hx'⟩ := hmemB x hxB
        obtain ⟨_, hy'⟩ := hmemB y hyB
        exact hf ⟨x, hx⟩ hx' ⟨y, hy⟩ hy' hxy
      let fV : V → Fin 6 := fun x => if hx : x ∈ U then f ⟨x, hx⟩ else 0
      have hfV_prop : ∀ x ∈ B c, ∀ y ∈ B c, (C.labelGraph c).Adj x y → fV x ≠ fV y := by
        intro x hxB y hyB hxy
        have hxU : x ∈ U := (Finset.mem_filter.mp hxB).1
        have hyU : y ∈ U := (Finset.mem_filter.mp hyB).1
        simp only [fV, hxU, hyU, ↓reduceDIte]
        exact hcol_prop x hxB y hyB hxy hxU hyU
      have hv_in_A : v ∈ A c := Finset.mem_filter.mpr ⟨hvU, Or.inl rfl⟩
      have hu_in_A : u_nb ∈ A c := Finset.mem_filter.mpr ⟨hu_nbU, Or.inr hvu_nb⟩
      have hAB : A c ⊆ B c := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxU, h1 | h2⟩
        · exact Finset.mem_filter.mpr ⟨hxU, Or.inl h1⟩
        · exact Finset.mem_filter.mpr ⟨hxU, Or.inr (Or.inl h2)⟩
      have hBU : B c ⊆ U := Finset.filter_subset _ _
      -- Bound 1: w_U(B c) <= 6 / M
      have hB_bound : (∑ x ∈ B c, w U x) ≤ 6 / M := by
        let I : Fin 6 → Finset V := fun r => (B c).filter fun x => fV x = r
        have hpart : (∑ x ∈ B c, w U x) = ∑ r : Fin 6, ∑ x ∈ I r, w U x := by
          rw [← Finset.sum_biUnion]
          · congr 1
            ext x
            simp only [I, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
            exact ⟨fun hx => ⟨fV x, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
          · intro r1 _ r2 _ hne
            change Disjoint (I r1) (I r2)
            rw [Finset.disjoint_left]
            intro x h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hpart]
        have hIr : ∀ r : Fin 6, (∑ x ∈ I r, w U x) ≤ 1 / M := by
          intro r
          have hIrB : I r ⊆ B c := Finset.filter_subset _ _
          have hIrU : I r ⊆ U := hIrB.trans hBU
          have hlt : (I r).card < n := by
            rw [← hUn]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨hIrU, fun heq => ?_⟩
            have hvI : v ∈ I r := heq ▸ hvU
            have huI : u_nb ∈ I r := heq ▸ hu_nbU
            exact hfV_prop v (hAB hv_in_A) u_nb (hAB hu_in_A) hvu_nb
              ((Finset.mem_filter.mp hvI).2.trans (Finset.mem_filter.mp huI).2.symm)
          have hih := ih (I r).card hlt (I r) rfl
          have hdrop : ∀ x ∈ I r, M * w U x ≤ w (I r) x := by
            intro x hxI
            have hxB : x ∈ B c := hIrB hxI
            apply hw_drop hIrU (hBc_col x hxB)
            intro hcI
            obtain ⟨y, hyI, hxy⟩ := (Finset.mem_filter.mp hcI).2
            exact hfV_prop x hxB y (hIrB hyI) hxy
              ((Finset.mem_filter.mp hxI).2.trans (Finset.mem_filter.mp hyI).2.symm)
          have hsum_le : M * (∑ x ∈ I r, w U x) ≤ ∑ x ∈ I r, w (I r) x := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum hdrop
          rw [le_div_iff₀ hM_pos, mul_comm]
          linarith
        calc (∑ r : Fin 6, ∑ x ∈ I r, w U x) ≤ ∑ _r : Fin 6, (1 / M) :=
              Finset.sum_le_sum fun r _ => hIr r
          _ = 6 / M := by simp [div_eq_mul_inv]
      -- Bound 2: pick heaviest color class Ar inside A c, form W = Ar ∪ (U \ B c)
      let Ar : Fin 6 → Finset V := fun r => (A c).filter fun x => fV x = r
      have hpartA : (∑ x ∈ A c, w U x) = ∑ r : Fin 6, ∑ x ∈ Ar r, w U x := by
        rw [← Finset.sum_biUnion]
        · congr 1
          ext x
          simp only [Ar, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun hx => ⟨fV x, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
        · intro r1 _ r2 _ hne
          change Disjoint (Ar r1) (Ar r2)
          rw [Finset.disjoint_left]
          intro x h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hex_r : ∃ r : Fin 6, (∑ x ∈ A c, w U x) / 6 ≤ ∑ x ∈ Ar r, w U x := by
        by_contra hall
        push Not at hall
        have hlt_sum : (∑ r : Fin 6, ∑ x ∈ Ar r, w U x) < ∑ _r : Fin 6, (∑ x ∈ A c, w U x) / 6 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ => hall r
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt_sum
        rw [← hpartA] at hlt_sum
        linarith
      obtain ⟨r, hr⟩ := hex_r
      let W : Finset V := Ar r ∪ (U \ B c)
      have hArA : Ar r ⊆ A c := Finset.filter_subset _ _
      have hArB : Ar r ⊆ B c := hArA.trans hAB
      have hWU : W ⊆ U := Finset.union_subset (hArB.trans hBU) Finset.sdiff_subset
      have hdisjW : Disjoint (Ar r) (U \ B c) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx2).2 (hArB hx1)
      have hW_lt : W.card < n := by
        rw [← hUn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hWU, fun heq => ?_⟩
        have hvW : v ∈ W := heq ▸ hvU
        have huW : u_nb ∈ W := heq ▸ hu_nbU
        have hvAr : v ∈ Ar r := by
          rcases Finset.mem_union.mp hvW with h | h
          · exact h
          · exact ((Finset.mem_sdiff.mp h).2 (hAB hv_in_A)).elim
        have huAr : u_nb ∈ Ar r := by
          rcases Finset.mem_union.mp huW with h | h
          · exact h
          · exact ((Finset.mem_sdiff.mp h).2 (hAB hu_in_A)).elim
        exact hfV_prop v (hAB hv_in_A) u_nb (hAB hu_in_A) hvu_nb
          ((Finset.mem_filter.mp hvAr).2.trans (Finset.mem_filter.mp huAr).2.symm)
      have hihW := ih W.card hW_lt W rfl
      have hdropA : ∀ x ∈ Ar r, M * w U x ≤ w W x := by
        intro x hxAr
        have hxA : x ∈ A c := hArA hxAr
        have hxB : x ∈ B c := hAB hxA
        apply hw_drop hWU (hBc_col x hxB)
        intro hcW
        obtain ⟨y, hyW, hxy⟩ := (Finset.mem_filter.mp hcW).2
        rcases Finset.mem_union.mp hyW with hyAr | hyS
        · exact hfV_prop x hxB y (hArB hyAr) hxy
            ((Finset.mem_filter.mp hxAr).2.trans (Finset.mem_filter.mp hyAr).2.symm)
        · have hyU : y ∈ U := (Finset.mem_sdiff.mp hyS).1
          have hyNotB : y ∉ B c := (Finset.mem_sdiff.mp hyS).2
          apply hyNotB
          refine Finset.mem_filter.mpr ⟨hyU, ?_⟩
          rcases (Finset.mem_filter.mp hxA).2 with rfl | hvx
          · exact Or.inr (Or.inl hxy)
          · exact Or.inr (Or.inr ⟨x, (Finset.mem_filter.mp hxA).1, hvx, hxy⟩)
      have hsum_Ar : M * (∑ x ∈ Ar r, w U x) ≤ ∑ x ∈ Ar r, w W x := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hdropA
      have hsum_S : (∑ x ∈ U \ B c, w U x) ≤ ∑ x ∈ U \ B c, w W x :=
        Finset.sum_le_sum fun x _ => hw_mono hWU x
      have hsplitU : (∑ x ∈ B c, w U x) + ∑ x ∈ U \ B c, w U x = ∑ x ∈ U, w U x := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hBU]
      have hW_sum : (∑ x ∈ W, w W x) = (∑ x ∈ Ar r, w W x) + ∑ x ∈ U \ B c, w W x :=
        Finset.sum_union hdisjW
      have hMA : (M / 6) * (∑ x ∈ A c, w U x) < ∑ x ∈ B c, w U x := by
        have h1 : (M / 6) * (∑ x ∈ A c, w U x) ≤ M * (∑ x ∈ Ar r, w U x) := by
          have : (M / 6) * (∑ x ∈ A c, w U x) = M * ((∑ x ∈ A c, w U x) / 6) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hr hM_pos.le
        linarith
      have hM6 : M / 6 = Real.sqrt (k : ℝ) := by dsimp [M]; ring
      have h6M : 6 / M = 1 / Real.sqrt (k : ℝ) := by
        dsimp [M]; field_simp
      rw [hM6] at hMA
      rw [h6M] at hB_bound
      have hlt_sq : Real.sqrt (k : ℝ) * (∑ x ∈ A c, w U x) < 1 / Real.sqrt (k : ℝ) :=
        lt_of_lt_of_le hMA hB_bound
      have hmul : (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * (∑ x ∈ A c, w U x) < 1 := by
        have := mul_lt_mul_of_pos_left hlt_sq hsqrt_pos
        have hcancel : Real.sqrt (k : ℝ) * (1 / Real.sqrt (k : ℝ)) = 1 := by
          field_simp
        linarith
      rw [Real.mul_self_sqrt hk_pos.le] at hmul
      rwa [lt_div_iff₀ hk_pos, mul_comm]
    -- Cover all of U by {A c | c ∈ cols U v}
    have hcover : (∑ x ∈ U, w U x) ≤ ∑ c ∈ cols U v, ∑ x ∈ A c, w U x := by
      have hswap : (∑ c ∈ cols U v, ∑ x ∈ A c, w U x) =
          ∑ x ∈ U, (∑ c ∈ cols U v, if x ∈ A c then w U x else 0) := by
        trans ∑ c ∈ cols U v, ∑ x ∈ U, (if x ∈ A c then w U x else 0)
        · apply Finset.sum_congr rfl
          intro c _
          rw [← Finset.sum_filter]
          congr 1
          ext x
          simp only [Finset.mem_filter, A]
          tauto
        · exact Finset.sum_comm
      rw [hswap]
      apply Finset.sum_le_sum
      intro x hxU
      have hex_c : ∃ c ∈ cols U v, x ∈ A c := by
        by_cases hxv : x = v
        · subst hxv
          obtain ⟨c0, hc0⟩ := hcol_ne
          exact ⟨c0, hc0, Finset.mem_filter.mpr ⟨hvU, Or.inl rfl⟩⟩
        · let cx := C.get v x (Ne.symm hxv)
          have hadj : (C.labelGraph cx).Adj v x :=
            (TopEdgeLabeling.labelGraph_adj v x).mpr ⟨Ne.symm hxv, rfl⟩
          exact ⟨cx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxU, hadj⟩,
            Finset.mem_filter.mpr ⟨hxU, Or.inr hadj⟩⟩
      obtain ⟨cx, hcx, hxA⟩ := hex_c
      calc w U x = (if x ∈ A cx then w U x else 0) := by simp [hxA]
        _ ≤ ∑ c ∈ cols U v, if x ∈ A c then w U x else 0 :=
            Finset.single_le_sum (f := fun c => if x ∈ A c then w U x else 0)
              (fun c _ => by split_ifs <;> [exact hw_nonneg U x; exact le_rfl]) hcx
    have hsum_lt : (∑ c ∈ cols U v, ∑ x ∈ A c, w U x) < ∑ _c ∈ cols U v, (1 / (k : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hcol_ne hA_bound
    have hcard_le : ((cols U v).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (cols U v)).trans (by simp)
    have hconst : (∑ _c ∈ cols U v, (1 / (k : ℝ))) ≤ 1 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_one_div, div_le_one hk_pos]
      exact hcard_le
    linarith

/-! ### 5. Main theorem for `Erdos554.erdos_554.variants.n_eq_two.R2.H1` -/

theorem H1_proof : ∀ᶠ k : ℕ in atTop,
    (SimpleGraph.multicolourGraphRamsey k (SimpleGraph.cycleGraph 5) : ℝ) ≤
      (7 : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) * (1 / 2)) := by
  refine Filter.eventually_atTop.mpr ⟨1, fun k hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  let M : ℝ := 6 * Real.sqrt (k : ℝ)
  have hM_pos : (0 : ℝ) < M := by dsimp [M]; positivity
  have hM_ge1 : (1 : ℝ) ≤ M := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
    dsimp [M]; linarith
  have hMk : M ^ k = (6 : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) * (1 / 2)) := by
    have hM' : M = 6 * (k : ℝ) ^ (1 / 2 : ℝ) := by simp [M, Real.sqrt_eq_rpow]
    rw [hM', mul_pow, ← Real.rpow_mul_natCast hk_pos.le]
    congr 1
    rw [mul_comm]
  let N : ℕ := ⌊M ^ k⌋₊ + 1
  have hN_mem : N ∈ {n : ℕ | ∀ C : TopEdgeLabeling (Fin n) (Fin k),
      ∃ i, (cycleGraph 5).IsContained (C.labelGraph i)} := by
    intro C
    by_contra hfree
    push Not at hfree
    have hfree' : ∀ c : Fin k, ¬ (cycleGraph 5).IsContained (C.labelGraph c) :=
      fun c hc => (hfree c).false hc.some
    have hw := weight_sum_le_one hk C hfree' N Finset.univ (by simp)
    have hterm : ∀ x : Fin N, (M ^ k)⁻¹ ≤
        (M ^ (Finset.univ.filter fun c : Fin k => ∃ y ∈ (Finset.univ : Finset (Fin N)),
          (C.labelGraph c).Adj x y).card)⁻¹ := by
      intro x
      have hcard : (Finset.univ.filter fun c : Fin k => ∃ y ∈ (Finset.univ : Finset (Fin N)),
          (C.labelGraph c).Adj x y).card ≤ k :=
        (Finset.card_le_univ _).trans (by simp)
      exact inv_anti₀ (pow_pos hM_pos _) (pow_le_pow_right₀ hM_ge1 hcard)
    have hsum_ge : (N : ℝ) * (M ^ k)⁻¹ ≤ 1 := by
      calc (N : ℝ) * (M ^ k)⁻¹ = ∑ _x : Fin N, (M ^ k)⁻¹ := by simp
        _ ≤ ∑ x ∈ (Finset.univ : Finset (Fin N)),
            (M ^ (Finset.univ.filter fun c : Fin k => ∃ y ∈ (Finset.univ : Finset (Fin N)),
              (C.labelGraph c).Adj x y).card)⁻¹ := Finset.sum_le_sum fun x _ => hterm x
        _ ≤ 1 := by simpa [M] using hw
    have hN_le : (N : ℝ) ≤ M ^ k := by
      rwa [mul_inv_le_iff₀ (pow_pos hM_pos _), one_mul] at hsum_ge
    have hN_gt : M ^ k < (N : ℝ) := by
      dsimp [N]
      exact_mod_cast Nat.lt_floor_add_one (M ^ k)
    linarith
  have hram_le : SimpleGraph.multicolourGraphRamsey k (SimpleGraph.cycleGraph 5) ≤ N :=
    Nat.sInf_le hN_mem
  have hN_le_add : (N : ℝ) ≤ M ^ k + 1 := by
    dsimp [N]
    push_cast
    linarith [Nat.floor_le (pow_nonneg hM_pos.le k)]
  have hpow_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((k : ℝ) * (1 / 2)) :=
    Real.one_le_rpow (by exact_mod_cast hk) (by positivity)
  have h67_all : ∀ m : ℕ, 1 ≤ m → (6 : ℝ) ^ m + 1 ≤ (7 : ℝ) ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m _ ihm =>
      have h6pos : (0 : ℝ) ≤ (6 : ℝ) ^ m := by positivity
      calc (6 : ℝ) ^ (m + 1) + 1 = 6 * (6 : ℝ) ^ m + 1 := by rw [pow_succ']
        _ ≤ 6 * (6 : ℝ) ^ m + 6 := by linarith
        _ = 6 * ((6 : ℝ) ^ m + 1) := by ring
        _ ≤ 7 * ((6 : ℝ) ^ m + 1) := by linarith
        _ ≤ 7 * (7 : ℝ) ^ m := by linarith
        _ = (7 : ℝ) ^ (m + 1) := by rw [pow_succ']
  have h67 : (6 : ℝ) ^ k + 1 ≤ (7 : ℝ) ^ k := h67_all k hk
  calc (SimpleGraph.multicolourGraphRamsey k (SimpleGraph.cycleGraph 5) : ℝ)
      ≤ (N : ℝ) := by exact_mod_cast hram_le
    _ ≤ M ^ k + 1 := hN_le_add
    _ = (6 : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) * (1 / 2)) + 1 := by rw [hMk]
    _ ≤ (6 : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) * (1 / 2)) + (k : ℝ) ^ ((k : ℝ) * (1 / 2)) := by linarith
    _ = ((6 : ℝ) ^ k + 1) * (k : ℝ) ^ ((k : ℝ) * (1 / 2)) := by ring
    _ ≤ (7 : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) * (1 / 2)) :=
        mul_le_mul_of_nonneg_right h67 (by positivity)

end OMA554H1

theorem OMA.solution : OMA.R_Erdos554_erdos_554_variants_n_eq_two_R2.H1 :=
  OMA554H1.H1_proof
