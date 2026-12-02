import OMAReductions.R_Erdos544_erdos_544_parts_i_R2

/-!
# Separated Anchor Replacement Lower Bound for R(3, k + 1) (Erdős 544)

Proves `OMA.R_Erdos544_erdos_544_parts_i_R2.H2`: given a triangle-free graph `G` on
`Fin o ⊕ Fin r` with independence number `< k` whose `r` anchors form an independent set
with pairwise disjoint neighborhoods in `Fin o`, replacing each anchor `a` by two vertices
`(a, 0) ∈ A`, `(a, 1) ∈ B` joined by a complete bipartite graph minus the matching
`{(a, 0), (a, 1)}`, plus two extra vertices `a* ∈ A`, `b* ∈ B` joined to all of the opposite
part, produces a triangle-free graph `H` on `o + 2 * r + 2` vertices with independence number
at most `k`, yielding `o + 2 * r + 2 < classicalRamsey 3 (k + 1)`.
-/

open SimpleGraph

lemma erdos544_ramsey_three_exists (l : ℕ) :
    ∃ N : ℕ, ∀ C : SimpleGraph (Fin N),
      (completeGraph (Fin 3)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ := by
  classical
  induction l with
  | zero =>
    refine ⟨0, fun C => Or.inr ⟨⟨⟨Fin.elim0, fun {a} => Fin.elim0 a⟩, fun a => Fin.elim0 a⟩⟩⟩
  | succ l ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + l + 1, fun C => ?_⟩
    let v₀ : Fin (N + l + 1) := ⟨0, by omega⟩
    let U : Finset (Fin (N + l + 1)) := Finset.univ.erase v₀
    let S₁ : Finset (Fin (N + l + 1)) := U.filter (fun u => C.Adj v₀ u)
    let S₂ : Finset (Fin (N + l + 1)) := U.filter (fun u => ¬ C.Adj v₀ u)
    have hU : U.card = N + l := by simp [U]
    have hsplit : S₁.card + S₂.card = U.card := by
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun u hu₁ hu₂ =>
        (Finset.mem_filter.mp hu₂).2 (Finset.mem_filter.mp hu₁).2
      have hun : S₁ ∪ S₂ = U := by
        ext u
        simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hun]
    by_cases hS₁ : l + 1 ≤ S₁.card
    · by_cases hadj : ∃ u ∈ S₁, ∃ w ∈ S₁, C.Adj u w
      · obtain ⟨u, hu, w, hw, huw⟩ := hadj
        have hu' := Finset.mem_filter.mp hu
        have hw' := Finset.mem_filter.mp hw
        have huv₀ : v₀ ≠ u := (Finset.mem_erase.mp hu'.1).1.symm
        have hwv₀ : v₀ ≠ w := (Finset.mem_erase.mp hw'.1).1.symm
        have huw_ne : u ≠ w := C.ne_of_adj huw
        let φ : Fin 3 → Fin (N + l + 1) := fun i => match i with
          | ⟨0, _⟩ => v₀
          | ⟨1, _⟩ => u
          | ⟨2, _⟩ => w
        refine Or.inl ⟨⟨⟨φ, ?_⟩, ?_⟩⟩
        · intro a b hab
          fin_cases a <;> fin_cases b <;>
            first | exact absurd rfl hab | exact hu'.2 | exact hw'.2 |
              exact hu'.2.symm | exact hw'.2.symm | exact huw | exact huw.symm
        · intro a b hab
          fin_cases a <;> fin_cases b <;> simp only [φ] at hab <;>
            first | rfl | exact False.elim (huv₀ hab) | exact False.elim (huv₀ hab.symm) |
              exact False.elim (hwv₀ hab) | exact False.elim (hwv₀ hab.symm) |
              exact False.elim (huw_ne hab) | exact False.elim (huw_ne hab.symm)
      · obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hS₁
        let e := (T.equivFinOfCardEq hTcard).symm
        let ψ : Fin (l + 1) → Fin (N + l + 1) := fun i => (e i).1
        have hψ_inj : Function.Injective ψ := fun a b h => e.injective (Subtype.ext h)
        refine Or.inr ⟨⟨⟨ψ, ?_⟩, hψ_inj⟩⟩
        intro a b hab
        have hmemA : ψ a ∈ S₁ := hTsub (e a).2
        have hmemB : ψ b ∈ S₁ := hTsub (e b).2
        refine ⟨hψ_inj.ne hab, fun hc => hadj ⟨ψ a, hmemA, ψ b, hmemB, hc⟩⟩
    · have hS₂ : N ≤ S₂.card := by omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hS₂
      let e := (T.equivFinOfCardEq hTcard).symm
      let g : Fin N → Fin (N + l + 1) := fun i => (e i).1
      have hg_inj : Function.Injective g := fun a b h => e.injective (Subtype.ext h)
      have hg_mem : ∀ i, g i ∈ S₂ := fun i => hTsub (e i).2
      have hg_ne : ∀ i, g i ≠ v₀ := fun i => (Finset.mem_erase.mp (Finset.mem_filter.mp (hg_mem i)).1).1
      have hg_nadj : ∀ i, ¬ C.Adj v₀ (g i) := fun i => (Finset.mem_filter.mp (hg_mem i)).2
      rcases hN (C.comap g) with h3 | hl
      · obtain ⟨φ⟩ := h3
        exact Or.inl ⟨⟨⟨g ∘ φ, fun hab => φ.toHom.map_adj hab⟩, hg_inj.comp φ.injective⟩⟩
      · obtain ⟨φ⟩ := hl
        let ψ : Fin (l + 1) → Fin (N + l + 1) := fun i =>
          if h : i.1 < l then g (φ ⟨i.1, h⟩) else v₀
        have hψ_inj : Function.Injective ψ := by
          intro a b hab
          by_cases ha : a.1 < l <;> by_cases hb : b.1 < l
          · simp only [ψ, dif_pos ha, dif_pos hb] at hab
            exact Fin.ext (Fin.mk.inj (φ.injective (hg_inj hab)))
          · simp only [ψ, dif_pos ha, dif_neg hb] at hab
            exact False.elim (hg_ne _ hab)
          · simp only [ψ, dif_neg ha, dif_pos hb] at hab
            exact False.elim (hg_ne _ hab.symm)
          · exact Fin.ext (by omega)
        refine Or.inr ⟨⟨⟨ψ, ?_⟩, hψ_inj⟩⟩
        intro a b hab
        refine ⟨hψ_inj.ne hab, ?_⟩
        by_cases ha : a.1 < l <;> by_cases hb : b.1 < l
        · simp only [ψ, dif_pos ha, dif_pos hb]
          have hne : (⟨a.1, ha⟩ : Fin l) ≠ ⟨b.1, hb⟩ := fun h =>
            hab (Fin.ext (Fin.mk.inj h))
          exact (φ.toHom.map_adj hne).2
        · simp only [ψ, dif_pos ha, dif_neg hb]
          exact fun hc => hg_nadj _ hc.symm
        · simp only [ψ, dif_neg ha, dif_pos hb]
          exact fun hc => hg_nadj _ hc
        · exact False.elim (hab (Fin.ext (by omega)))

def erdos544_adjH {o r : ℕ} (G : SimpleGraph (Fin o ⊕ Fin r))
    (u v : Fin o ⊕ (Fin (r + 1) ⊕ Fin (r + 1))) : Prop :=
  match u, v with
  | .inl x, .inl y => G.Adj (.inl x) (.inl y)
  | .inl x, .inr (.inl i) => ∃ hi : i.1 < r, G.Adj (.inl x) (.inr ⟨i.1, hi⟩)
  | .inl x, .inr (.inr j) => ∃ hj : j.1 < r, G.Adj (.inl x) (.inr ⟨j.1, hj⟩)
  | .inr (.inl i), .inl y => ∃ hi : i.1 < r, G.Adj (.inl y) (.inr ⟨i.1, hi⟩)
  | .inr (.inr j), .inl y => ∃ hj : j.1 < r, G.Adj (.inl y) (.inr ⟨j.1, hj⟩)
  | .inr (.inl i), .inr (.inr j) => i ≠ j ∨ (i.1 = r ∧ j.1 = r)
  | .inr (.inr j), .inr (.inl i) => i ≠ j ∨ (i.1 = r ∧ j.1 = r)
  | .inr (.inl _), .inr (.inl _) => False
  | .inr (.inr _), .inr (.inr _) => False

def erdos544_graph {o r : ℕ} (G : SimpleGraph (Fin o ⊕ Fin r)) :
    SimpleGraph (Fin o ⊕ (Fin (r + 1) ⊕ Fin (r + 1))) where
  Adj := erdos544_adjH G
  symm := ⟨fun u v huv => by
    rcases u with x | (i | j) <;> rcases v with y | (i' | j') <;>
      dsimp only [erdos544_adjH] at huv ⊢
    all_goals first | exact huv.symm | exact huv⟩
  loopless := ⟨fun u => match u with
    | .inl x => G.loopless.irrefl (.inl x)
    | .inr (.inl _) => id
    | .inr (.inr _) => id⟩

lemma erdos544_graph_cliqueFree_three {o r : ℕ} (G : SimpleGraph (Fin o ⊕ Fin r))
    (htri : G.CliqueFree 3)
    (hsep : ∀ (x : Fin o) (a b : Fin r), G.Adj (.inl x) (.inr a) → G.Adj (.inl x) (.inr b) → a = b) :
    (erdos544_graph G).CliqueFree 3 := by
  let H := erdos544_graph G
  have g_no_tri : ∀ {u v w : Fin o ⊕ Fin r}, G.Adj u v → G.Adj u w → G.Adj v w → False := by
    intro u v w huv huw hvw
    apply htri {u, v, w}
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact huv
      · exact huw
      · exact huv.symm
      · exact absurd rfl hab
      · exact hvw
      · exact huw.symm
      · exact hvw.symm
      · exact absurd rfl hab
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [G.ne_of_adj hvw]
      · simp [G.ne_of_adj huv, G.ne_of_adj huw]
  have no_oab : ∀ {x : Fin o} {i j : Fin (r + 1)},
      H.Adj (.inl x) (.inr (.inl i)) → H.Adj (.inl x) (.inr (.inr j)) →
      H.Adj (.inr (.inl i)) (.inr (.inr j)) → False := by
    intro x i j hxi hxj hij
    obtain ⟨hi, gxi⟩ := hxi
    obtain ⟨hj, gxj⟩ := hxj
    have heq := hsep x ⟨i.1, hi⟩ ⟨j.1, hj⟩ gxi gxj
    have hij_eq : i = j := Fin.ext (Fin.mk.inj heq)
    rcases hij with hne | hr
    · exact hne hij_eq
    · exact absurd hr.1 (by omega)
  have no_aa : ∀ {i₁ i₂ : Fin (r + 1)}, H.Adj (.inr (.inl i₁)) (.inr (.inl i₂)) → False :=
    fun h => h
  have no_bb : ∀ {j₁ j₂ : Fin (r + 1)}, H.Adj (.inr (.inr j₁)) (.inr (.inr j₂)) → False :=
    fun h => h
  have no_ooo : ∀ {x y z : Fin o}, H.Adj (.inl x) (.inl y) → H.Adj (.inl x) (.inl z) →
      H.Adj (.inl y) (.inl z) → False :=
    fun hxy hxz hyz => g_no_tri hxy hxz hyz
  have no_ooa : ∀ {x y : Fin o} {i : Fin (r + 1)}, H.Adj (.inl x) (.inl y) →
      H.Adj (.inl x) (.inr (.inl i)) → H.Adj (.inl y) (.inr (.inl i)) → False := by
    intro x y i hxy hxi hyi
    obtain ⟨_, h₁⟩ := hxi
    obtain ⟨_, h₂⟩ := hyi
    exact g_no_tri hxy h₁ h₂
  have no_oob : ∀ {x y : Fin o} {j : Fin (r + 1)}, H.Adj (.inl x) (.inl y) →
      H.Adj (.inl x) (.inr (.inr j)) → H.Adj (.inl y) (.inr (.inr j)) → False := by
    intro x y j hxy hxj hyj
    obtain ⟨_, h₁⟩ := hxj
    obtain ⟨_, h₂⟩ := hyj
    exact g_no_tri hxy h₁ h₂
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have hab' : H.Adj a b := hs.isClique (by simp) (by simp) hab
  have hac' : H.Adj a c := hs.isClique (by simp) (by simp) hac
  have hbc' : H.Adj b c := hs.isClique (by simp) (by simp) hbc
  rcases a with x₁ | (i₁ | j₁) <;> rcases b with x₂ | (i₂ | j₂) <;> rcases c with x₃ | (i₃ | j₃) <;>
    first
    | exact no_aa hab' | exact no_aa hac' | exact no_aa hbc'
    | exact no_bb hab' | exact no_bb hac' | exact no_bb hbc'
    | exact no_ooo hab' hac' hbc'
    | exact no_ooa hab' hac' hbc' | exact no_ooa hac' hab' hbc'.symm | exact no_ooa hbc' hab'.symm hac'.symm
    | exact no_oob hab' hac' hbc' | exact no_oob hac' hab' hbc'.symm | exact no_oob hbc' hab'.symm hac'.symm
    | exact no_oab hab' hac' hbc'
    | exact no_oab hac' hab' hbc'.symm
    | exact no_oab hab'.symm hbc' hac'
    | exact no_oab hbc' hab'.symm hac'.symm
    | exact no_oab hac'.symm hbc'.symm hab'
    | exact no_oab hbc'.symm hac'.symm hab'.symm

lemma erdos544_graph_compl_cliqueFree {k o r : ℕ} (G : SimpleGraph (Fin o ⊕ Fin r))
    (hind : Gᶜ.CliqueFree k)
    (hanc : ∀ a b : Fin r, ¬ G.Adj (.inr a) (.inr b)) :
    (erdos544_graph G)ᶜ.CliqueFree (k + 1) := by
  let V := Fin o ⊕ (Fin (r + 1) ⊕ Fin (r + 1))
  let H := erdos544_graph G
  intro s hs
  let JO : Finset (Fin o) := Finset.univ.filter (fun x => Sum.inl x ∈ s)
  let JA : Finset (Fin (r + 1)) := Finset.univ.filter (fun i => Sum.inr (.inl i) ∈ s)
  let JB : Finset (Fin (r + 1)) := Finset.univ.filter (fun j => Sum.inr (.inr j) ∈ s)
  let SO : Finset V := JO.image Sum.inl
  let SA : Finset V := JA.image (fun i => Sum.inr (.inl i))
  let SB : Finset V := JB.image (fun j => Sum.inr (.inr j))
  have hSO_card : SO.card = JO.card := Finset.card_image_of_injective _ Sum.inl_injective
  have hSA_card : SA.card = JA.card := Finset.card_image_of_injective _ fun a b h => by
    injection h with h'; injection h'
  have hSB_card : SB.card = JB.card := Finset.card_image_of_injective _ fun a b h => by
    injection h with h'; injection h'
  have hdisj_OA : Disjoint SO SA := Finset.disjoint_left.mpr fun v hv₁ hv₂ => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv₂
    cases hi
  have hdisj_OB : Disjoint SO SB := Finset.disjoint_left.mpr fun v hv₁ hv₂ => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv₂
    cases hj
  have hdisj_AB : Disjoint SA SB := Finset.disjoint_left.mpr fun v hv₁ hv₂ => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv₂
    cases hj
  have hunion : s = SO ∪ (SA ∪ SB) := by
    ext v
    simp only [Finset.mem_union, SO, SA, SB, JO, JA, JB, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rcases v with x | (i | j)
    · exact ⟨fun h => Or.inl ⟨x, h, rfl⟩,
        by rintro (⟨y, hy, h⟩ | ⟨i, _, h⟩ | ⟨j, _, h⟩) <;> cases h; exact hy⟩
    · exact ⟨fun h => Or.inr (Or.inl ⟨i, h, rfl⟩),
        by rintro (⟨y, _, h⟩ | ⟨a, ha, h⟩ | ⟨j, _, h⟩) <;> cases h; exact ha⟩
    · exact ⟨fun h => Or.inr (Or.inr ⟨j, h, rfl⟩),
        by rintro (⟨y, _, h⟩ | ⟨a, _, h⟩ | ⟨b, hb, h⟩) <;> cases h; exact hb⟩
  have hcards : JO.card + JA.card + JB.card = k + 1 := by
    have hc := hs.card_eq
    rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_OA, hdisj_OB⟩),
      Finset.card_union_of_disjoint hdisj_AB, hSO_card, hSA_card, hSB_card] at hc
    omega
  have side_elim : ∀ (JP : Finset (Fin (r + 1))),
      JO.card + JP.card = k + 1 →
      (∀ x ∈ JO, ∀ (i : Fin (r + 1)) (hi : i.1 < r), i ∈ JP →
        ¬ G.Adj (.inl x) (.inr ⟨i.1, hi⟩)) → False := by
    intro JP hsum hnadj
    let JP' : Finset (Fin (r + 1)) := JP.filter (fun i => i.1 < r)
    have hJP_sub : JP ⊆ insert (Fin.last r) JP' := by
      intro i hi
      by_cases hir : i.1 < r
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi, hir⟩)
      · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by simp [Fin.val_last]; omega)))
    have hJP_le : JP.card ≤ JP'.card + 1 :=
      (Finset.card_le_card hJP_sub).trans (Finset.card_insert_le _ _)
    have hk_le : k ≤ JO.card + JP'.card := by omega
    let fO : Fin o → Fin o ⊕ Fin r := Sum.inl
    let fP : {i : Fin (r + 1) // i ∈ JP'} → Fin o ⊕ Fin r := fun ⟨i, hi⟩ =>
      Sum.inr ⟨i.1, (Finset.mem_filter.mp hi).2⟩
    have hfP_inj : Function.Injective fP := fun ⟨a, ha⟩ ⟨b, hb⟩ h => by
      injection h with h'; injection h' with hv; exact Subtype.ext (Fin.ext hv)
    let T₀ : Finset (Fin o ⊕ Fin r) := JO.image fO
    let T₁ : Finset (Fin o ⊕ Fin r) := JP'.attach.image fP
    have hdisj_T : Disjoint T₀ T₁ := Finset.disjoint_left.mpr fun v hv₀ hv₁ => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv₀
      obtain ⟨⟨i, hi⟩, _, hiv⟩ := Finset.mem_image.mp hv₁
      cases hiv
    let T : Finset (Fin o ⊕ Fin r) := T₀ ∪ T₁
    have hT_card : k ≤ T.card := by
      rw [Finset.card_union_of_disjoint hdisj_T,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ hfP_inj, Finset.card_attach]
      exact hk_le
    obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hT_card
    have hmem_T : ∀ {w}, w ∈ T →
        (∃ x ∈ JO, w = Sum.inl x) ∨
        (∃ (i : Fin (r + 1)) (hi : i ∈ JP'), w = Sum.inr ⟨i.1, (Finset.mem_filter.mp hi).2⟩) := by
      intro w hw
      rcases Finset.mem_union.mp hw with hw₀ | hw₁
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw₀
        exact Or.inl ⟨x, hx, rfl⟩
      · obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hw₁
        exact Or.inr ⟨i, hi, rfl⟩
    apply hind T'
    refine ⟨?_, hT'card⟩
    intro u hu v hv huv
    have huT := hT'sub hu
    have hvT := hT'sub hv
    refine ⟨huv, ?_⟩
    rcases hmem_T huT with ⟨x, hx, rfl⟩ | ⟨i, hi, rfl⟩ <;>
      rcases hmem_T hvT with ⟨y, hy, rfl⟩ | ⟨j, hj, rfl⟩
    · have hxs : Sum.inl x ∈ s := (Finset.mem_filter.mp hx).2
      have hys : Sum.inl y ∈ s := (Finset.mem_filter.mp hy).2
      have hne : (Sum.inl x : V) ≠ Sum.inl y := fun h =>
        huv (by injection h with h'; exact congrArg Sum.inl h')
      exact (hs.isClique hxs hys hne).2
    · exact hnadj x hx j (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hj).1
    · intro giy
      exact hnadj y hy i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi).1 giy.symm
    · exact hanc ⟨i.1, (Finset.mem_filter.mp hi).2⟩ ⟨j.1, (Finset.mem_filter.mp hj).2⟩
  by_cases hAB : JA.Nonempty ∧ JB.Nonempty
  · obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := hAB
    have hpair : ∀ i ∈ JA, ∀ j ∈ JB, i = j ∧ i.1 < r := by
      intro i hi j hj
      have hmem_i : Sum.inr (.inl i) ∈ s := (Finset.mem_filter.mp hi).2
      have hmem_j : Sum.inr (.inr j) ∈ s := (Finset.mem_filter.mp hj).2
      have hne : (Sum.inr (.inl i) : V) ≠ Sum.inr (.inr j) := by simp
      have hadj := (hs.isClique hmem_i hmem_j hne).2
      dsimp only [H, erdos544_graph, erdos544_adjH] at hadj
      have hij : i = j := by by_contra hn; exact hadj (Or.inl hn)
      refine ⟨hij, ?_⟩
      by_contra hn
      have hi_r : i.1 = r := by omega
      exact hadj (Or.inr ⟨hi_r, by rw [← hij]; exact hi_r⟩)
    have hi₀_eq := hpair i₀ hi₀ j₀ hj₀
    have hJA_le : JA.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
      ((hpair a ha j₀ hj₀).1).trans ((hpair b hb j₀ hj₀).1).symm
    have hJB_le : JB.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
      ((hpair i₀ hi₀ a ha).1).symm.trans (hpair i₀ hi₀ b hb).1
    have hJA1 : JA.card = 1 := le_antisymm hJA_le (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
    have hJB1 : JB.card = 1 := le_antisymm hJB_le (Finset.card_pos.mpr ⟨j₀, hj₀⟩)
    have hJOk : JO.card + 1 = k := by omega
    let a₀ : Fin o ⊕ Fin r := Sum.inr ⟨i₀.1, hi₀_eq.2⟩
    let T : Finset (Fin o ⊕ Fin r) := insert a₀ (JO.image Sum.inl)
    have ha₀_not : a₀ ∉ JO.image Sum.inl := by
      intro h
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
      dsimp only [a₀] at hx
      cases hx
    have hT_card : T.card = k := by
      rw [Finset.card_insert_of_notMem ha₀_not, Finset.card_image_of_injective _ Sum.inl_injective, hJOk]
    apply hind T
    refine ⟨?_, hT_card⟩
    intro u hu v hv huv
    refine ⟨huv, ?_⟩
    have hmem_T : ∀ {w}, w ∈ (T : Set (Fin o ⊕ Fin r)) → w = a₀ ∨ ∃ x ∈ JO, w = Sum.inl x := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Or.inl rfl
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw'
        exact Or.inr ⟨x, hx, rfl⟩
    rcases hmem_T hu with rfl | ⟨x, hx, rfl⟩ <;> rcases hmem_T hv with rfl | ⟨y, hy, rfl⟩
    · exact absurd rfl huv
    · have hys : Sum.inl y ∈ s := (Finset.mem_filter.mp hy).2
      have his : Sum.inr (.inl i₀) ∈ s := (Finset.mem_filter.mp hi₀).2
      have hne : (Sum.inl y : V) ≠ Sum.inr (.inl i₀) := by simp
      have hc := (hs.isClique hys his hne).2
      intro gxy
      exact hc ⟨hi₀_eq.2, gxy.symm⟩
    · have hxs : Sum.inl x ∈ s := (Finset.mem_filter.mp hx).2
      have his : Sum.inr (.inl i₀) ∈ s := (Finset.mem_filter.mp hi₀).2
      have hne : (Sum.inl x : V) ≠ Sum.inr (.inl i₀) := by simp
      have hc := (hs.isClique hxs his hne).2
      intro gxy
      exact hc ⟨hi₀_eq.2, gxy⟩
    · have hxs : Sum.inl x ∈ s := (Finset.mem_filter.mp hx).2
      have hys : Sum.inl y ∈ s := (Finset.mem_filter.mp hy).2
      have hne : (Sum.inl x : V) ≠ Sum.inl y := fun h =>
        huv (by injection h with h'; exact congrArg Sum.inl h')
      exact (hs.isClique hxs hys hne).2
  · rcases not_and_or.mp hAB with hA_empty | hB_empty
    · have hJA0 : JA.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hA_empty)
      exact side_elim JB (by omega) fun x hx j hj_lt hj =>
        fun gxj => (hs.isClique (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hj).2 (by simp)).2 ⟨hj_lt, gxj⟩
    · have hJB0 : JB.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hB_empty)
      exact side_elim JA (by omega) fun x hx i hi_lt hi =>
        fun gxi => (hs.isClique (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hi).2 (by simp)).2 ⟨hi_lt, gxi⟩

theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_i_R2.H2 := by
  intro k o r G htri hind hanc hsep
  let V := Fin o ⊕ (Fin (r + 1) ⊕ Fin (r + 1))
  let H := erdos544_graph G
  have hH_tri : H.CliqueFree 3 := erdos544_graph_cliqueFree_three G htri hsep
  have hH_ind : Hᶜ.CliqueFree (k + 1) := erdos544_graph_compl_cliqueFree G hind hanc
  let S : Set ℕ := { n : ℕ | ∀ C : SimpleGraph (Fin n),
    (completeGraph (Fin 3)).IsContained C ∨ (completeGraph (Fin (k + 1))).IsContained Cᶜ }
  have hS_ne : S.Nonempty := erdos544_ramsey_three_exists (k + 1)
  have hmem : sInf S ∈ S := Nat.sInf_mem hS_ne
  change o + 2 * r + 2 < sInf S
  by_contra! h_le
  have hcardV : Fintype.card (Fin (o + 2 * r + 2)) = Fintype.card V := by
    simp only [V, Fintype.card_fin, Fintype.card_sum]
    omega
  let e : Fin (o + 2 * r + 2) ≃ V := Fintype.equivOfCardEq hcardV
  let f : Fin (sInf S) → V := fun i => e (Fin.castLE h_le i)
  have hf_inj : Function.Injective f := e.injective.comp (Fin.castLE_injective h_le)
  rcases hmem (H.comap f) with htri_sub | hind_sub
  · obtain ⟨φ⟩ := htri_sub
    apply hH_tri (Finset.univ.image (f ∘ φ))
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
      have hab_ne : a ≠ b := fun h => huv (by rw [h])
      exact φ.toHom.map_adj hab_ne
    · have hcomp : Function.Injective (f ∘ φ) := hf_inj.comp fun a b h => φ.injective h
      rw [Finset.card_image_of_injective _ hcomp, Finset.card_univ, Fintype.card_fin]
  · obtain ⟨φ⟩ := hind_sub
    apply hH_ind (Finset.univ.image (f ∘ φ))
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
      have hab_ne : a ≠ b := fun h => huv (by rw [h])
      have hadj := φ.toHom.map_adj hab_ne
      exact ⟨huv, hadj.2⟩
    · have hcomp : Function.Injective (f ∘ φ) := hf_inj.comp fun a b h => φ.injective h
      rw [Finset.card_image_of_injective _ hcomp, Finset.card_univ, Fintype.card_fin]
