import OMAStatements.S_wp_earth_moon_problem

/-!
Reduction R1 for the Earth-Moon problem (`wp-earth-moon-problem`).

In `main`, we assume Euler's planar edge bound `H1` (`|E| ≤ 3|V| - 6` for `|V| ≥ 3`) and deduce:
* every finite biplanar graph has `|E| ≤ 6|V| - 12` (`|V| ≥ 3`) and is `12`-colorable;
* every finite biplanar graph on `|V| ≤ 23` vertices is `11`-colorable (`12|V| - 24 < 11|V|`);
* any minimal counterexample to `11`-colorability has `|V| ≥ 24`, minimum degree `≥ 11`, and
  chromatic number `12`.

This reduces Gethner's conjecture (`IsGreatest ... 11`) to three clean, strictly simpler goals:
* `H1`: Euler's edge bound `|E| ≤ 3|V| - 6` for topological planar graphs with `|V| ≥ 3`;
* `H2`: no `12`-chromatic biplanar graph with `|V| ≥ 24` and minimum degree `≥ 11` exists;
* `H3`: an `11`-chromatic biplanar graph exists.
-/

namespace OMA.R_wp_earth_moon_problem_R1

open OMA.S_wp_earth_moon_problem SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ Fintype.card V → IsPlanar G → G.edgeFinset.card ≤ 3 * Fintype.card V - 6

def H2 : Prop :=
  ¬ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    24 ≤ Fintype.card V ∧ (∀ v, 11 ≤ G.degree v) ∧ IsBiplanar G ∧ G.chromaticNumber = 12

def H3 : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), IsBiplanar G ∧ G.chromaticNumber = 11

lemma sym2_map_val_inj {V : Type} {s : Set V} :
    Function.Injective (Sym2.map (Subtype.val : s → V)) := by
  intro e₁ e₂ h
  refine Sym2.inductionOn₂ e₁ e₂ ?_ h
  intro a b c d hab
  simp only [Sym2.map_mk, Sym2.eq_iff] at hab ⊢
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨Subtype.val_injective h1, Subtype.val_injective h2⟩
  · exact Or.inr ⟨Subtype.val_injective h1, Subtype.val_injective h2⟩

lemma isPlanar_induce {V : Type} {G : SimpleGraph V} (h : IsPlanar G) (s : Set V) :
    IsPlanar (G.induce s) := by
  rcases h with ⟨pos, arc, hpos, harc_inj, harc_end, harc_v, harc_disj⟩
  have hmem : ∀ e ∈ (G.induce s).edgeSet, Sym2.map (Subtype.val : s → V) e ∈ G.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ a b => exact he
  let f : (G.induce s).edgeSet → G.edgeSet :=
    fun e => ⟨Sym2.map Subtype.val e.1, hmem e.1 e.2⟩
  have hf_inj : Function.Injective f := by
    intro e₁ e₂ hfe
    apply Subtype.ext
    exact sym2_map_val_inj (congrArg Subtype.val hfe)
  refine ⟨fun u => pos u.1, fun e => arc (f e), ?_, ?_, ?_, ?_, ?_⟩
  · exact hpos.comp Subtype.val_injective
  · intro e
    exact harc_inj (f e)
  · intro e
    have he_eq : Sym2.map (fun u : s => pos u.1) e.1 =
        Sym2.map pos (Sym2.map Subtype.val e.1) := by
      induction e.1 using Sym2.ind with
      | _ a b => rfl
    rw [he_eq]
    exact harc_end (f e)
  · intro e t ht w
    exact harc_v (f e) t ht w.1
  · intro e₁ e₂ hne s₁ t₁ hs₁ ht₁
    exact harc_disj (f e₁) (f e₂) (fun heq => hne (hf_inj heq)) s₁ t₁ hs₁ ht₁

lemma isBiplanar_induce {V : Type} {G : SimpleGraph V} (h : IsBiplanar G) (s : Set V) :
    IsBiplanar (G.induce s) := by
  rcases h with ⟨G₁, G₂, h1, h2, hG⟩
  refine ⟨G₁.induce s, G₂.induce s, isPlanar_induce h1 s, isPlanar_induce h2 s, ?_⟩
  ext a b
  simp [hG]

lemma card_subtype_ne {V : Type} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter fun x : V => x ∈ ({w : V | w ≠ v})) = Finset.univ.erase v := by
    ext w
    simp [Finset.mem_erase, ne_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

lemma colorable_of_induce_ne {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (k : ℕ)
    (hdeg : G.degree v < k) (hc : (G.induce {w : V | w ≠ v}).Colorable k) :
    G.Colorable k := by
  rcases hc with ⟨C⟩
  let used : Finset (Fin k) :=
    (G.neighborFinset v).attach.image fun w =>
      C ⟨w.1, (G.ne_of_adj ((G.mem_neighborFinset v w.1).mp w.2)).symm⟩
  have hcard : used.card < (Finset.univ : Finset (Fin k)).card := by
    calc
      used.card ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
      _ = (G.neighborFinset v).card := Finset.card_attach
      _ = G.degree v := rfl
      _ < k := hdeg
      _ = (Finset.univ : Finset (Fin k)).card := (Fintype.card_fin k).symm
  obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨⟨fun w => if hw : w = v then c else C ⟨w, hw⟩, ?_⟩⟩
  intro x y hxy
  by_cases hx : x = v
  · subst hx
    have hy : y ≠ x := (G.ne_of_adj hxy).symm
    simp only [dif_neg hy]
    intro heq
    apply hc_not
    refine Finset.mem_image.mpr
      ⟨⟨y, (G.mem_neighborFinset x y).mpr hxy⟩, Finset.mem_attach _ _, ?_⟩
    exact heq.symm
  · by_cases hy : y = v
    · subst hy
      simp only [dif_neg hx]
      intro heq
      apply hc_not
      refine Finset.mem_image.mpr
        ⟨⟨x, (G.mem_neighborFinset y x).mpr hxy.symm⟩, Finset.mem_attach _ _, ?_⟩
      exact heq
    · simp only [dif_neg hx, dif_neg hy]
      exact C.valid hxy

lemma biplanar_edge_bound (h1 : H1) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 3 ≤ Fintype.card V) (hbi : IsBiplanar G) :
    G.edgeFinset.card ≤ 6 * Fintype.card V - 12 := by
  classical
  rcases hbi with ⟨G₁, G₂, hp₁, hp₂, hG⟩
  have hb₁ : G₁.edgeFinset.card ≤ 3 * Fintype.card V - 6 := h1 V G₁ hV hp₁
  have hb₂ : G₂.edgeFinset.card ≤ 3 * Fintype.card V - 6 := h1 V G₂ hV hp₂
  have hle : G.edgeFinset.card ≤ (G₁ ⊔ G₂).edgeFinset.card := by
    simp only [SimpleGraph.edgeFinset, Set.toFinset_card, Fintype.card_eq_nat_card]
    rw [hG]
  have hsup : (G₁ ⊔ G₂).edgeFinset.card ≤ G₁.edgeFinset.card + G₂.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_sup]
    exact Finset.card_union_le _ _
  omega

lemma biplanar_exists_low_deg (h1 : H1) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 3 ≤ Fintype.card V) (hbi : IsBiplanar G)
    {d : ℕ} (hd : 2 * (6 * Fintype.card V - 12) < d * Fintype.card V) :
    ∃ v : V, G.degree v < d := by
  by_contra hnone
  push Not at hnone
  have hsum_lo : d * Fintype.card V ≤ ∑ v : V, G.degree v := by
    calc
      d * Fintype.card V = ∑ _v : V, d := by simp [mul_comm]
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ => hnone v
  have hedge := biplanar_edge_bound h1 G hV hbi
  have hsum_hi : ∑ v : V, G.degree v ≤ 2 * (6 * Fintype.card V - 12) := by
    rw [G.sum_degrees_eq_twice_card_edges]
    omega
  omega

lemma biplanar_colorable_of_le (h1 : H1) :
    ∀ n (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → IsBiplanar G →
      ∀ k : ℕ, (k = 12 ∨ (k = 11 ∧ n ≤ 23)) → G.Colorable k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G hn hbi k hk
    classical
    by_cases hnk : n ≤ k
    · exact (G.colorable_of_fintype).mono (hn ▸ hnk)
    · have hkn : k < n := Nat.lt_of_not_ge hnk
      have hV3 : 3 ≤ Fintype.card V := by
        rcases hk with rfl | ⟨rfl, _⟩ <;> omega
      have hdeg_cond : 2 * (6 * Fintype.card V - 12) < k * Fintype.card V := by
        rcases hk with rfl | ⟨rfl, hn23⟩ <;> omega
      obtain ⟨v, hv⟩ := biplanar_exists_low_deg h1 G hV3 hbi hdeg_cond
      let s : Set V := {w : V | w ≠ v}
      have hcard_s : Fintype.card s = n - 1 := by
        rw [← hn]
        exact card_subtype_ne v
      have hlt : n - 1 < n := by omega
      have hhk' : k = 12 ∨ (k = 11 ∧ n - 1 ≤ 23) := by
        rcases hk with rfl | ⟨rfl, hn23⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, by omega⟩
      have hsub := ih (n - 1) hlt s (G.induce s) hcard_s (isBiplanar_induce hbi s) k hhk'
      exact colorable_of_induce_ne G v k hv hsub

lemma colorable_eleven_of_biplanar (h1 : H1) (h2 : H2) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsBiplanar G → G.Colorable 11 := by
  classical
  by_contra hbad
  push Not at hbad
  let P : ℕ → Prop := fun m =>
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = m ∧ IsBiplanar G ∧ ¬ G.Colorable 11
  have hex : ∃ m, P m := by
    rcases hbad with ⟨V, hFV, G, hbi, hnot⟩
    exact ⟨Fintype.card V, V, hFV, G, rfl, hbi, hnot⟩
  let m₀ : ℕ := Nat.find hex
  have hm₀ : P m₀ := Nat.find_spec hex
  rcases hm₀ with ⟨V₀, hFV₀, G₀, hcard₀, hbi₀, hnot₀⟩
  have hm24 : 24 ≤ m₀ := by
    by_contra hm23
    have hmle : m₀ ≤ 23 := by omega
    exact hnot₀ (biplanar_colorable_of_le h1 m₀ V₀ G₀ hcard₀ hbi₀ 11 (Or.inr ⟨rfl, hmle⟩))
  have hmdeg : ∀ v : V₀, 11 ≤ G₀.degree v := by
    intro v
    by_contra hlt
    have hv11 : G₀.degree v < 11 := by omega
    let s : Set V₀ := {w : V₀ | w ≠ v}
    have hcard_s : Fintype.card s = m₀ - 1 := by
      rw [← hcard₀]
      exact card_subtype_ne v
    have hlt_m : m₀ - 1 < m₀ := by omega
    have hnot_sub : ¬ P (m₀ - 1) := Nat.find_min hex hlt_m
    have hcol_s : (G₀.induce s).Colorable 11 := by
      by_contra hnc
      exact hnot_sub ⟨s, inferInstance, G₀.induce s, hcard_s, isBiplanar_induce hbi₀ s, hnc⟩
    exact hnot₀ (colorable_of_induce_ne G₀ v 11 hv11 hcol_s)
  have hcol12 : G₀.Colorable 12 :=
    biplanar_colorable_of_le h1 m₀ V₀ G₀ hcard₀ hbi₀ 12 (Or.inl rfl)
  have hchi_le : G₀.chromaticNumber ≤ 12 := hcol12.chromaticNumber_le
  have hchi_gt : ¬ G₀.chromaticNumber ≤ ((11 : ℕ) : ℕ∞) := by
    rw [SimpleGraph.chromaticNumber_le_iff_colorable]
    exact hnot₀
  have hlt11 : ((11 : ℕ) : ℕ∞) < G₀.chromaticNumber := lt_of_not_ge hchi_gt
  have h12 : (12 : ℕ∞) ≤ G₀.chromaticNumber := by
    have h := ENat.natCast_add_one_le_iff.mpr hlt11
    norm_num at h
    exact h
  have hchi12 : G₀.chromaticNumber = 12 := le_antisymm hchi_le h12
  exact h2 ⟨V₀, hFV₀, inferInstance, G₀, inferInstance, hcard₀ ▸ hm24, hmdeg, hbi₀, hchi12⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_earth_moon_problem.main := by
  intro h1 h2 h3
  refine ⟨h3, ?_⟩
  rintro k ⟨V, _, G, hbi, rfl⟩
  exact (colorable_eleven_of_biplanar h1 h2 V G hbi).chromaticNumber_le

end OMA.R_wp_earth_moon_problem_R1
