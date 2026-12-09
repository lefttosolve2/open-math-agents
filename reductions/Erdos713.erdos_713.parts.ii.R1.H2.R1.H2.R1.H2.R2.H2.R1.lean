import OMAReductions.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R2
import Mathlib.Data.Fintype.CardEmbedding

/-!
The rectangular extremal bound controls the regular host exponent through the actual
color-class sizes. With three vertices in the smaller part there are only four
possible neighborhoods in the larger part.
-/

namespace OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R2_H2_R1

open SimpleGraph Finset Filter
open scoped Classical Topology

private theorem complement_colors {q : ℕ} {G : SimpleGraph (Fin q)}
    {R : Finset (Fin q)} (colors : ∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R)) :
    ∀ u v, G.Adj u v → (u ∈ Rᶜ ↔ v ∉ Rᶜ) := by
  intro u v adj
  simp only [Finset.mem_compl,not_not]
  have h := colors u v adj
  tauto

private theorem ordered_parts {q : ℕ} (G : SimpleGraph (Fin q)) (hb : G.IsBipartite) :
    ∃ R : Finset (Fin q), R.card ≤ Rᶜ.card ∧
      ∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R) := by
  obtain ⟨c⟩ := hb
  let R := (univ : Finset (Fin q)).filter (fun v => c v = 0)
  have colors : ∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R) := by
    intro u v adj
    have hne := c.valid adj
    simp only [R,mem_filter,mem_univ,true_and]
    by_cases hu : c u = 0
    · simp [hu,show c v ≠ 0 from fun hv => hne (hu.trans hv.symm)]
    · have hv : c v = 0 := by
        by_contra! hv
        exact hne ((Fin.eq_one_of_ne_zero _ hu).trans (Fin.eq_one_of_ne_zero _ hv).symm)
      simp [hu,hv]
  by_cases h : R.card ≤ Rᶜ.card
  · exact ⟨R,h,colors⟩
  · exact ⟨Rᶜ,by simpa using (le_of_not_ge h),complement_colors colors⟩

private theorem neighbors_in_part {q : ℕ} {G : SimpleGraph (Fin q)} {R : Finset (Fin q)}
    (colors : ∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R))
    {v : Fin q} (hv : v ∉ R) : G.neighborFinset v ⊆ R := by
  intro w hw
  exact (colors w v ((G.mem_neighborFinset _ _).mp hw).symm).mpr hv

private theorem three_le_part {q : ℕ} {G : SimpleGraph (Fin q)} {R : Finset (Fin q)}
    (colors : ∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R))
    (hside : ∃ v ∉ R, 3 ≤ G.degree v) : 3 ≤ R.card := by
  obtain ⟨v,hv,hdegree⟩ := hside
  exact hdegree.trans ((G.card_neighborFinset_eq_degree v) ▸ card_le_card (neighbors_in_part colors hv))

theorem triple_and_pair_neighborhoods {q : ℕ} {G : SimpleGraph (Fin q)}
    {R : Finset (Fin q)} (hR : R.card = 3)
    (colors : ∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R))
    (hmin : ∀ v, 2 ≤ G.degree v) (hside : ∃ v ∉ R, 3 ≤ G.degree v) :
    (∃ v ∉ R, G.neighborFinset v = R) ∧
      ∀ v ∉ R, G.neighborFinset v = R ∨
        ∃ a ∈ R, G.neighborFinset v = R.erase a := by
  constructor
  · obtain ⟨v,hv,hdegree⟩ := hside
    refine ⟨v,hv,eq_of_subset_of_card_le (neighbors_in_part colors hv) ?_⟩
    simpa [hR,G.card_neighborFinset_eq_degree v] using hdegree
  · intro v hv
    let N := G.neighborFinset v
    have hNR : N ⊆ R := neighbors_in_part colors hv
    by_cases heq : N = R
    · exact Or.inl heq
    have hN₁ : 2 ≤ N.card := by simpa [N,G.card_neighborFinset_eq_degree v] using hmin v
    have hN₂ : N.card < R.card := lt_of_not_ge fun h => heq (eq_of_subset_of_card_le hNR h)
    have hd : (R \ N).card = 1 := by rw [card_sdiff_of_subset hNR]; omega
    obtain ⟨a,ha⟩ := card_eq_one.mp hd
    have hdiff : a ∈ R \ N := ha.symm ▸ mem_singleton_self a
    refine Or.inr ⟨a,(mem_sdiff.mp hdiff).1,?_⟩
    change N = R.erase a
    ext w
    constructor
    · intro hw
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hdiff).2 (e ▸ hw), hNR hw⟩
    · intro hw
      by_contra! hn
      have he : w ∈ R \ N := mem_sdiff.mpr ⟨(mem_erase.mp hw).2,hn⟩
      rw [ha,mem_singleton] at he
      exact (mem_erase.mp hw).1 he

theorem contained_in_part_biclique {q : ℕ} (G : SimpleGraph (Fin q))
    (R : Finset (Fin q)) (colors : ∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R)) :
    G ⊑ completeBipartiteGraph (Fin R.card) (Fin Rᶜ.card) := by
  let l : R ≃ Fin R.card := (Fintype.equivFin R).trans (finCongr (Fintype.card_coe R))
  let r : (Rᶜ : Finset (Fin q)) ≃ Fin Rᶜ.card :=
    (Fintype.equivFin (Rᶜ : Finset (Fin q))).trans (finCongr (Fintype.card_coe _))
  let f : Fin q → Fin R.card ⊕ Fin Rᶜ.card := fun v =>
    if hv : v ∈ R then .inl (l ⟨v,hv⟩) else .inr (r ⟨v,Finset.mem_compl.mpr hv⟩)
  let back : Fin R.card ⊕ Fin Rᶜ.card → Fin q :=
    Sum.elim (fun a => (l.symm a).val) (fun b => (r.symm b).val)
  have hf : Function.LeftInverse back f := by
    intro v
    by_cases hv : v ∈ R <;> simp [f,back,hv]
  refine ⟨⟨⟨f,?_⟩,hf.injective⟩⟩
  intro u v adj
  have h := colors u v adj
  by_cases hu : u ∈ R
  · simp [f,hu,h.mp hu]
  · have hv : v ∈ R := by by_contra! hv; exact hu (h.mpr hv)
    simp [f,hu,hv]


-- Generalize the rectangular incidence count from @mucoucah's Erdos713.parts.i.R4
-- to any finite vertex type, so it applies directly to the two regular parts.
private theorem rectangular_degree_count {s t : ℕ} {V : Type*} [Fintype V] (X : SimpleGraph V) [DecidableRel X.Adj]
    (free : (completeBipartiteGraph (Fin s) (Fin t)).Free X) :
    (∑ v : V, (X.degree v).descFactorial s) ≤ (Fintype.card V) ^ s * (t - 1) := by
  let R (v : V) (f : Fin s ↪ V) : Prop := ∀ i, X.Adj v (f i)
  have hrow (v : V) :
      (univ.bipartiteAbove R v).card = (X.degree v).descFactorial s := by
    let e : (univ.bipartiteAbove R v) ≃ (Fin s ↪ X.neighborFinset v) :=
      { toFun := fun f =>
          ⟨fun i => ⟨f.val i, (mem_neighborFinset X v _).mpr (((mem_bipartiteAbove R).mp f.property).2 i)⟩,
            fun _ _ h => f.val.injective (congrArg Subtype.val h)⟩
        invFun := fun f =>
          ⟨f.trans (Function.Embedding.subtype _),
            (mem_bipartiteAbove R).mpr ⟨mem_univ _, fun i => (mem_neighborFinset X v _).mp (f i).property⟩⟩
        left_inv := fun f => Subtype.ext (Function.Embedding.ext fun _ => rfl)
        right_inv := fun f => Function.Embedding.ext fun _ => rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin]
    rw [Fintype.card_coe, card_neighborFinset_eq_degree]
  have hcol (f : Fin s ↪ V) : (univ.bipartiteBelow R f).card ≤ t - 1 := by
    have hlt : (univ.bipartiteBelow R f).card < t := by
      by_contra! hlarge
      obtain ⟨U, hU, hcard⟩ := exists_subset_card_eq hlarge
      apply free
      apply completeBipartiteGraph_isContained_iff.mpr
      refine ⟨univ.map f, U, by simp, by simpa using hcard, ?_⟩
      intro a ha b hb
      obtain ⟨i, -, rfl⟩ := mem_map.mp (mem_coe.mp ha)
      exact (((mem_bipartiteBelow R).mp (hU (mem_coe.mp hb))).2 i).symm
    omega
  calc
    _ = ∑ v : V, (univ.bipartiteAbove R v).card := by simp only [hrow]
    _ = ∑ f : Fin s ↪ V, (univ.bipartiteBelow R f).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ ≤ ∑ _ : Fin s ↪ V, (t - 1) := sum_le_sum (fun f _ => hcol f)
    _ = (Fintype.card V).descFactorial s * (t - 1) := by
      simp [Fintype.card_embedding_eq]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow (Fintype.card V) s)


private theorem regular_degree_upper {q : ℕ} (G : SimpleGraph (Fin q))
    (R : Finset (Fin q)) (colors : ∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R))
    (hR : 0 < R.card) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ℕ), 0 < s → ∀ (B : SimpleGraph (Fin s ⊕ Fin s)) (d : ℕ),
      B.IsRegularOfDegree d → G.Free B → (d : ℝ) ≤ K * (s : ℝ) ^ (1 - 1 / (R.card : ℝ)) := by
  let a := R.card
  let b := Rᶜ.card
  let γ : ℝ := 1 - 1 / (a : ℝ)
  let C : ℝ := (b : ℝ)+1
  have ha : 0 < a := hR
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hγ : 0 ≤ γ := sub_nonneg.mpr ((div_le_one haR).mpr ha1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hC1 : 1 ≤ C := by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) b]
  have hb : ((b-1 : ℕ) : ℝ) ≤ C^a := calc
    _ ≤ (b : ℝ) := by exact_mod_cast Nat.sub_le b 1
    _ ≤ C := by dsimp [C]; linarith
    _ ≤ C^a := le_self_pow₀ hC1 ha.ne'
  have hContained : G ⊑ completeBipartiteGraph (Fin a) (Fin b) :=
    contained_in_part_biclique G R colors
  refine ⟨C * (2 : ℝ)^γ + ((a-1 : ℕ) : ℝ), by positivity, ?_⟩
  intro s hs B d regular free
  have hfree : (completeBipartiteGraph (Fin a) (Fin b)).Free B :=
    fun h => free (hContained.trans h)
  have count := rectangular_degree_count B hfree
  simp only [regular.degree_eq,sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul]
    at count
  let D := d+1-a
  have hnat : (s+s) * D^a ≤ (s+s)^a*(b-1) :=
    (Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial d a)).trans count
  have hcount : (2*(s : ℝ)) * (D : ℝ)^a ≤ (2*(s : ℝ))^a*((b-1 : ℕ) : ℝ) := by
    have hcast : ((s+s : ℕ) : ℝ) * (D : ℝ)^a ≤ ((s+s : ℕ) : ℝ)^a*((b-1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_add,two_mul] using hcast
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have htwo : (0 : ℝ) < 2*(s : ℝ) := by positivity
  have hpowers : (((2*(s : ℝ)) ^ γ) : ℝ)^a = (2*(s : ℝ))^a/(2*(s : ℝ)) := by
    rw [← Real.rpow_natCast ((2*(s : ℝ))^γ) a, ← Real.rpow_mul htwo.le]
    dsimp only [γ]
    rw [sub_mul,one_mul,div_mul_cancel₀ _ haR.ne',Real.rpow_sub htwo,Real.rpow_natCast,Real.rpow_one]
  have hD : (D : ℝ) ≤ C*(2*(s : ℝ))^γ := by
    apply le_of_pow_le_pow_left₀ ha.ne' (by positivity)
    rw [mul_pow,hpowers]
    calc
      (D : ℝ)^a ≤ ((2*(s : ℝ))^a*((b-1 : ℕ) : ℝ))/(2*(s : ℝ)) :=
        (le_div_iff₀ htwo).mpr (by rwa [mul_comm ((D : ℝ)^a)])
      _ = ((b-1 : ℕ) : ℝ)*((2*(s : ℝ))^a/(2*(s : ℝ))) := by ring
      _ ≤ C^a*((2*(s : ℝ))^a/(2*(s : ℝ))) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
  have hd : (d : ℝ) ≤ (D : ℝ) + ((a-1 : ℕ) : ℝ) := by
    exact_mod_cast (show d ≤ D+(a-1) by dsimp [D]; omega)
  have hbound := hd.trans (add_le_add_left hD _)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hspos.le, ← mul_assoc] at hbound
  change (d : ℝ) ≤ (C * (2 : ℝ)^γ + ((a-1 : ℕ) : ℝ)) * (s : ℝ)^γ
  rw [add_mul]
  exact hbound.trans (add_le_add_right
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hs1 hγ)) _)

/-- The exponent cannot exceed the rectangular bound from either color class. -/
theorem exponent_le_part_ceiling {q : ℕ} (G : SimpleGraph (Fin q))
    (R : Finset (Fin q)) (colors : ∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R))
    (hR : 0 < R.card) {β : ℝ}
    (lower : ∃ c : ℝ, 0 < c ∧ ∃ᶠ s : ℕ in atTop,
      ∃ (B : SimpleGraph (Fin s ⊕ Fin s)) (j : ℕ),
        B ≤ completeBipartiteGraph _ _ ∧ B.IsRegularOfDegree (2 ^ j) ∧ G.Free B ∧
        c * (s : ℝ) ^ β ≤ (2 : ℝ) ^ j) :
    β ≤ 1 - 1 / (R.card : ℝ) := by
  let γ : ℝ := 1 - 1 / (R.card : ℝ)
  change β ≤ γ
  by_contra! high
  obtain ⟨K, _, hK⟩ := regular_degree_upper G R colors hR
  obtain ⟨c,hc,witness⟩ := lower
  have eventual : ∀ᶠ s : ℕ in atTop, K/c < (s : ℝ) ^ (β-γ) :=
    ((tendsto_rpow_atTop (sub_pos.mpr high)).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  obtain ⟨s,⟨⟨B,j,_,hreg,hfree,hlower⟩,hpos⟩,hlarge⟩ :=
    ((witness.and_eventually (eventually_gt_atTop (0 : ℕ))).and_eventually eventual).exists
  have hs : (0 : ℝ) < s := by exact_mod_cast hpos
  have hupper : (2 : ℝ)^j ≤ K * (s : ℝ)^γ := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hK s hpos B (2^j) hreg hfree
  have small : c * (s : ℝ)^(β-γ) ≤ K := by
    rw [Real.rpow_sub hs,← mul_div_assoc]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hs _)).mpr (hlower.trans hupper)
  have large : K < c * (s : ℝ)^(β-γ) := by
    simpa only [mul_comm] using (div_lt_iff₀ hc).mp hlarge
  exact large.not_ge small

/-- When the smaller part has three vertices, the other part is built from four
neighborhood types, with at least one full triple. The ceiling 2/3 is already rational. -/
def H1 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)) (R : Finset (Fin q)), G.Connected →
    (∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R)) → R.card = 3 → R.card ≤ Rᶜ.card →
    (∀ v ∈ R, 2 ≤ G.degree v) → (∃ v ∈ R, 3 ≤ G.degree v) →
    (∃ v ∉ R, G.neighborFinset v = R) →
    (∀ v ∉ R, G.neighborFinset v = R ∨ ∃ a ∈ R, G.neighborFinset v = R.erase a) →
    ∀ β : ℝ, β ∈ Set.Ioo (1 / 2 : ℝ) (2 / 3) →
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ (B : SimpleGraph (Fin s ⊕ Fin s)) (j : ℕ),
        B ≤ completeBipartiteGraph _ _ → B.IsRegularOfDegree (2 ^ j) → G.Free B →
        (2 : ℝ) ^ j ≤ C * (s : ℝ) ^ β) →
      (∃ c : ℝ, 0 < c ∧ ∃ᶠ s : ℕ in atTop, ∃ (B : SimpleGraph (Fin s ⊕ Fin s)) (j : ℕ),
        B ≤ completeBipartiteGraph _ _ ∧ B.IsRegularOfDegree (2 ^ j) ∧ G.Free B ∧
        c * (s : ℝ) ^ β ≤ (2 : ℝ) ^ j) →
      β ∈ Set.range ((↑) : ℚ → ℝ)

/-- Two larger parts, and exponents strictly below the bound from the smaller part. -/
def H2 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)) (R : Finset (Fin q)), G.Connected →
    (∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R)) → 4 ≤ R.card → R.card ≤ Rᶜ.card →
    (∀ v, 2 ≤ G.degree v) → (∃ v ∈ R, 3 ≤ G.degree v) → (∃ v ∉ R, 3 ≤ G.degree v) →
    ∀ β : ℝ, β ∈ Set.Ioo (1 / 2 : ℝ) (1 - 1 / (R.card : ℝ)) →
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ (B : SimpleGraph (Fin s ⊕ Fin s)) (j : ℕ),
        B ≤ completeBipartiteGraph _ _ → B.IsRegularOfDegree (2 ^ j) → G.Free B →
        (2 : ℝ) ^ j ≤ C * (s : ℝ) ^ β) →
      (∃ c : ℝ, 0 < c ∧ ∃ᶠ s : ℕ in atTop, ∃ (B : SimpleGraph (Fin s ⊕ Fin s)) (j : ℕ),
        B ≤ completeBipartiteGraph _ _ ∧ B.IsRegularOfDegree (2 ^ j) ∧ G.Free B ∧
        c * (s : ℝ) ^ β ≤ (2 : ℝ) ^ j) →
      β ∈ Set.range ((↑) : ℚ → ℝ)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro small large q G conn bip minDegree both β hβ upper lower
  obtain ⟨R,hR,colors⟩ := ordered_parts G bip
  have onRight := both R colors
  have onLeft : ∃ v ∈ R, 3 ≤ G.degree v := by
    obtain ⟨v,hv,hd⟩ := both Rᶜ (complement_colors colors)
    exact ⟨v,by simpa using hv,hd⟩
  have h3 := three_le_part colors onRight
  have ceiling := exponent_le_part_ceiling G R colors (by omega) lower
  by_cases equal : β = 1 - 1 / (R.card : ℝ)
  · refine ⟨1 - 1 / (R.card : ℚ),?_⟩
    push_cast
    exact equal.symm
  have strict := lt_of_le_of_ne ceiling equal
  by_cases three : R.card = 3
  · obtain ⟨triple,types⟩ := triple_and_pair_neighborhoods three colors minDegree onRight
    have hceiling : (1 : ℝ) - 1 / (R.card : ℝ) = 2 / 3 := by norm_num [three]
    have hβ' : β ∈ Set.Ioo (1 / 2 : ℝ) (2 / 3) := ⟨hβ.1,hceiling ▸ strict⟩
    exact small q G R conn colors three hR (fun v _ => minDegree v) onLeft triple types β hβ' upper lower
  · exact large q G R conn colors (by omega) hR minDegree onLeft onRight β
      ⟨hβ.1,strict⟩ upper lower

end OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R2_H2_R1
