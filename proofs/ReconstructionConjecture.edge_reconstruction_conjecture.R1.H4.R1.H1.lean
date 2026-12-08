import OMAReductions.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H4_R1

/-!
# Pure-Card Degree Reattachment for Hypomorphic Graphs

Proof of `ReconstructionConjecture.edge_reconstruction_conjecture.R1.H4.R1.H1`:
if two hypomorphic finite simple graphs `G, H` on at least `3` vertices admit a vertex `v`
such that no neighbor `u` of `v` in `G` satisfies `deg_G(u) = deg_G(w) + 1` for any `w`,
then `G ≃g H`.

1. By Kelly's edge-count identity on `n ≥ 3` vertices, `∑_u deg_G(u) = ∑_u deg_H(u)` and
   `deg_G(x) = deg_H(σ x)` for every `x`, where `σ` is the hypomorphism bijection.
2. In the card `G - v`, each degree class is pure with respect to adjacency to `v`.
3. Comparing threshold degree counts `#{x ≠ v | t < deg(x)}` across a card isomorphism
   `φ : G - v ≃g H - σ v` forces `G.Adj x v ↔ H.Adj (φ x) (σ v)` for all `x ≠ v`.
4. Extending `φ` by `v ↦ σ v` yields a graph isomorphism `G ≃g H`.
-/

namespace EdgeReconPure

open SimpleGraph ReconstructionConjecture

private def deg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℕ :=
  (Finset.univ.filter (fun w => G.Adj u w)).card

private def dirEdges {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ u : V, deg G u

private lemma ncard_neighborSet_eq_deg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (G.neighborSet u).ncard = deg G u := by
  have hset : ((Finset.univ.filter (fun w => G.Adj u w) : Finset V) : Set V) =
      G.neighborSet u := by
    ext w
    simp [SimpleGraph.mem_neighborSet]
  rw [← hset, Set.ncard_coe_finset]
  rfl

private lemma deg_map {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (u : V) :
    deg G u = deg H (φ u) := by
  unfold deg
  refine Finset.card_bij (fun w _ => φ w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact φ.map_rel_iff.mpr hw
  · intro w₁ _ w₂ _ h
    exact φ.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h' : H.Adj (φ u) (φ (φ.symm y)) := by simpa using hy
    exact φ.map_rel_iff.mp h'

private lemma dirEdges_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) :
    dirEdges G = dirEdges H := by
  unfold dirEdges
  exact Fintype.sum_equiv φ.toEquiv _ _ (fun u => deg_map φ u)

private lemma deg_induce_add_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (x : ({v}ᶜ : Set V)) :
    deg (G.induce {v}ᶜ) x + (if G.Adj x.1 v then 1 else 0) = deg G x.1 := by
  unfold deg
  by_cases hadj : G.Adj x.1 v
  · rw [if_pos hadj]
    have hvmem : v ∈ Finset.univ.filter (fun w => G.Adj x.1 w) := by
      simp [hadj]
    have hbij :
        (Finset.univ.filter (fun y : ({v}ᶜ : Set V) => (G.induce {v}ᶜ).Adj x y)).card =
        ((Finset.univ.filter (fun w => G.Adj x.1 w)).erase v).card := by
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact Finset.mem_erase.mpr ⟨y.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
      · intro y₁ _ y₂ _ h
        exact Subtype.ext h
      · intro w hw
        rcases Finset.mem_erase.mp hw with ⟨hwne, hwf⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwf
        exact ⟨⟨w, hwne⟩, by simp [hwf], rfl⟩
    rw [hbij, Finset.card_erase_add_one hvmem]
  · rw [if_neg hadj, add_zero]
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hwne : w ≠ v := fun h => hadj (h ▸ hw)
      exact ⟨⟨w, hwne⟩, by simp [hw], rfl⟩

private lemma sum_adj_compl_eq_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (∑ x : ({v}ᶜ : Set V), if G.Adj x.1 v then 1 else 0) = deg G v := by
  rw [Finset.sum_boole]
  unfold deg
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (G.adj_comm _ _).mp hx
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hwne : w ≠ v := fun h => G.irrefl (h ▸ hw)
    exact ⟨⟨w, hwne⟩, by simp [(G.adj_comm _ _).mp hw], rfl⟩

private lemma sum_compl_add_self {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → ℕ) (v : V) :
    (∑ x : ({v}ᶜ : Set V), f x.1) + f v = ∑ u : V, f u := by
  have h1 : (∑ x : ({v}ᶜ : Set V), f x.1) = ∑ u ∈ Finset.univ.erase v, f u := by
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩
    · intro x₁ _ x₂ _ h
      exact Subtype.ext h
    · intro u hu
      exact ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩
    · intro _ _
      rfl
  rw [h1, Finset.sum_erase_add _ _ (Finset.mem_univ v)]

private lemma dirEdges_induce_add_two_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    dirEdges (G.induce {v}ᶜ) + 2 * deg G v = dirEdges G := by
  have hsum :
      ∑ x : ({v}ᶜ : Set V), (deg (G.induce {v}ᶜ) x + (if G.Adj x.1 v then 1 else 0)) =
      ∑ x : ({v}ᶜ : Set V), deg G x.1 :=
    Finset.sum_congr rfl (fun x _ => deg_induce_add_adj G v x)
  rw [Finset.sum_add_distrib, sum_adj_compl_eq_deg] at hsum
  have htot := sum_compl_add_self (deg G) v
  unfold dirEdges at *
  omega

private lemma deg_eq_of_hypomorphic {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hcard : 3 ≤ Fintype.card V)
    (σ : V ≃ V) (hσ : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) :
    ∀ v : V, deg G v = deg H (σ v) := by
  have hcard_eq : ∀ v : V, dirEdges (G.induce {v}ᶜ) = dirEdges (H.induce {σ v}ᶜ) := by
    intro v
    obtain ⟨φ⟩ := hσ v
    exact dirEdges_eq_of_iso φ
  have hsum_G :
      (∑ v : V, dirEdges (G.induce {v}ᶜ)) + 2 * dirEdges G =
      Fintype.card V * dirEdges G := by
    have h1 := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl
      (fun v _ => dirEdges_induce_add_two_deg G v)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at h1
    exact h1
  have hsum_H :
      (∑ v : V, dirEdges (H.induce {v}ᶜ)) + 2 * dirEdges H =
      Fintype.card V * dirEdges H := by
    have h1 := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl
      (fun v _ => dirEdges_induce_add_two_deg H v)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at h1
    exact h1
  have hsum_eq :
      (∑ v : V, dirEdges (G.induce {v}ᶜ)) = ∑ v : V, dirEdges (H.induce {v}ᶜ) :=
    Fintype.sum_equiv σ _ _ hcard_eq
  have hdir_eq : dirEdges G = dirEdges H := by
    have hmul : (Fintype.card V - 2) * dirEdges G = (Fintype.card V - 2) * dirEdges H := by
      have hG : (Fintype.card V - 2) * dirEdges G = ∑ v : V, dirEdges (G.induce {v}ᶜ) := by
        rw [Nat.sub_mul]
        omega
      have hH : (Fintype.card V - 2) * dirEdges H = ∑ v : V, dirEdges (H.induce {v}ᶜ) := by
        rw [Nat.sub_mul]
        omega
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  intro v
  have hGv := dirEdges_induce_add_two_deg G v
  have hHv := dirEdges_induce_add_two_deg H (σ v)
  have hcv := hcard_eq v
  omega

private lemma card_filter_lt_add_ite {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (p : α → Prop) [DecidablePred p] (t : ℕ) :
    (Finset.univ.filter (fun x => t < f x + if p x then 1 else 0)).card =
    (Finset.univ.filter (fun x => t < f x)).card +
    (Finset.univ.filter (fun x => f x = t ∧ p x)).card := by
  have hunion :
      Finset.univ.filter (fun x => t < f x + if p x then 1 else 0) =
      Finset.univ.filter (fun x => t < f x) ∪
      Finset.univ.filter (fun x => f x = t ∧ p x) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hp : p x
    · simp only [hp, ↓reduceIte, and_true]; omega
    · simp only [hp, ↓reduceIte, add_zero, and_false, or_false]
  have hdisj :
      Disjoint (Finset.univ.filter (fun x => t < f x))
        (Finset.univ.filter (fun x => f x = t ∧ p x)) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma card_lt_deg_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (σ : V ≃ V) (hdeg : ∀ u : V, deg G u = deg H (σ u))
    (v : V) (φ : G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ) (t : ℕ) :
    (Finset.univ.filter (fun x : ({v}ᶜ : Set V) => t < deg G x.1)).card =
    (Finset.univ.filter (fun x : ({v}ᶜ : Set V) => t < deg H (φ x).1)).card := by
  have h1 :
      (Finset.univ.filter (fun x : ({v}ᶜ : Set V) => t < deg G x.1)).card =
      (Finset.univ.filter (fun y : ({σ v}ᶜ : Set V) => t < deg H y.1)).card := by
    refine Finset.card_bij
      (fun x _ => ⟨σ x.1, fun h => x.2 (σ.injective h)⟩) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rwa [← hdeg x.1]
    · intro x₁ _ x₂ _ h
      exact Subtype.ext (σ.injective (congrArg Subtype.val h))
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hne : σ.symm y.1 ≠ v := fun h => y.2 (by simpa [h] using (σ.apply_symm_apply y.1).symm)
      refine ⟨⟨σ.symm y.1, hne⟩, ?_, Subtype.ext (σ.apply_symm_apply y.1)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hdeg, σ.apply_symm_apply]
      exact hy
  have h2 :
      (Finset.univ.filter (fun y : ({σ v}ᶜ : Set V) => t < deg H y.1)).card =
      (Finset.univ.filter (fun x : ({v}ᶜ : Set V) => t < deg H (φ x).1)).card := by
    refine Finset.card_bij (fun y _ => φ.symm y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      simpa using hy
    · intro y₁ _ y₂ _ h
      exact φ.symm.injective h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨φ x, by simp [hx], φ.symm_apply_apply x⟩
  exact h1.trans h2

end EdgeReconPure

/-- Solution to `ReconstructionConjecture.edge_reconstruction_conjecture.R1.H4.R1.H1`. -/
theorem OMA.solution :
    OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H4_R1.H1 := by
  classical
  intro V _ G H hcard hhyp hv
  obtain ⟨σ, hσ⟩ := hhyp
  obtain ⟨v, hv_pure⟩ := hv
  have hdeg : ∀ u : V, EdgeReconPure.deg G u = EdgeReconPure.deg H (σ u) :=
    EdgeReconPure.deg_eq_of_hypomorphic hcard σ hσ
  have hv_deg : ∀ u w : V, G.Adj v u →
      EdgeReconPure.deg G u ≠ EdgeReconPure.deg G w + 1 := by
    intro u w hadj
    have h := hv_pure u w hadj
    rwa [EdgeReconPure.ncard_neighborSet_eq_deg, EdgeReconPure.ncard_neighborSet_eq_deg] at h
  obtain ⟨φ⟩ := hσ v
  let d : ({v}ᶜ : Set V) → ℕ := fun x => EdgeReconPure.deg (G.induce {v}ᶜ) x
  have hd_H : ∀ x : ({v}ᶜ : Set V), EdgeReconPure.deg (H.induce {σ v}ᶜ) (φ x) = d x :=
    fun x => (EdgeReconPure.deg_map φ x).symm
  have hpure : ∀ x y : ({v}ᶜ : Set V), d x = d y → (G.Adj x.1 v ↔ G.Adj y.1 v) := by
    intro x y hxy
    have hx := EdgeReconPure.deg_induce_add_adj G v x
    have hy := EdgeReconPure.deg_induce_add_adj G v y
    constructor
    · intro hxv
      by_contra hyv
      rw [if_pos hxv] at hx
      rw [if_neg hyv, add_zero] at hy
      exact hv_deg x.1 y.1 ((G.adj_comm _ _).mp hxv) (by dsimp [d] at hxy; omega)
    · intro hyv
      by_contra hxv
      rw [if_neg hxv, add_zero] at hx
      rw [if_pos hyv] at hy
      exact hv_deg y.1 x.1 ((G.adj_comm _ _).mp hyv) (by dsimp [d] at hxy; omega)
  have hfiber_card : ∀ t : ℕ,
      (Finset.univ.filter (fun x : ({v}ᶜ : Set V) => d x = t ∧ G.Adj x.1 v)).card =
      (Finset.univ.filter (fun x : ({v}ᶜ : Set V) => d x = t ∧ H.Adj (φ x).1 (σ v))).card := by
    intro t
    have hlt := EdgeReconPure.card_lt_deg_eq σ hdeg v φ t
    have hG_eq :
        (Finset.univ.filter (fun x : ({v}ᶜ : Set V) => t < EdgeReconPure.deg G x.1)) =
        Finset.univ.filter (fun x : ({v}ᶜ : Set V) => t < d x + if G.Adj x.1 v then 1 else 0) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← EdgeReconPure.deg_induce_add_adj G v x]
    have hH_eq :
        (Finset.univ.filter (fun x : ({v}ᶜ : Set V) => t < EdgeReconPure.deg H (φ x).1)) =
        Finset.univ.filter
          (fun x : ({v}ᶜ : Set V) => t < d x + if H.Adj (φ x).1 (σ v) then 1 else 0) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← EdgeReconPure.deg_induce_add_adj H (σ v) (φ x), hd_H x]
    rw [hG_eq, hH_eq, EdgeReconPure.card_filter_lt_add_ite,
      EdgeReconPure.card_filter_lt_add_ite] at hlt
    omega
  have hadj_iff : ∀ x : ({v}ᶜ : Set V), G.Adj x.1 v ↔ H.Adj (φ x).1 (σ v) := by
    intro x₀
    set t := d x₀
    have hfc := hfiber_card t
    by_cases hG0 : G.Adj x₀.1 v
    · have hGfull :
          Finset.univ.filter (fun x : ({v}ᶜ : Set V) => d x = t ∧ G.Adj x.1 v) =
          Finset.univ.filter (fun x : ({v}ᶜ : Set V) => d x = t) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.1, fun hx => ⟨hx, (hpure x x₀ hx).mpr hG0⟩⟩
      have hHsub :
          Finset.univ.filter (fun x : ({v}ᶜ : Set V) => d x = t ∧ H.Adj (φ x).1 (σ v)) ⊆
          Finset.univ.filter (fun x : ({v}ᶜ : Set V) => d x = t) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx.1
      have hHfull :
          Finset.univ.filter (fun x : ({v}ᶜ : Set V) => d x = t ∧ H.Adj (φ x).1 (σ v)) =
          Finset.univ.filter (fun x : ({v}ᶜ : Set V) => d x = t) :=
        Finset.eq_of_subset_of_card_le hHsub (by rw [← hfc, hGfull])
      have hx₀ : x₀ ∈ Finset.univ.filter
          (fun x : ({v}ᶜ : Set V) => d x = t ∧ H.Adj (φ x).1 (σ v)) := by
        rw [hHfull]
        simp [t]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₀
      exact iff_of_true hG0 hx₀.2
    · have hGempty :
          Finset.univ.filter (fun x : ({v}ᶜ : Set V) => d x = t ∧ G.Adj x.1 v) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro ⟨hx, hxv⟩
        exact hG0 ((hpure x x₀ hx).mp hxv)
      have hHempty :
          Finset.univ.filter (fun x : ({v}ᶜ : Set V) => d x = t ∧ H.Adj (φ x).1 (σ v)) = ∅ :=
        Finset.card_eq_zero.mp (by rw [← hfc, hGempty]; simp)
      have hH0 : ¬ H.Adj (φ x₀).1 (σ v) := by
        intro hH0
        have hx₀ : x₀ ∈ Finset.univ.filter
            (fun x : ({v}ᶜ : Set V) => d x = t ∧ H.Adj (φ x).1 (σ v)) := by
          simp [t, hH0]
        rw [hHempty] at hx₀
        exact Finset.notMem_empty _ hx₀
      exact iff_of_false hG0 hH0
  refine ⟨⟨{
    toFun := fun u => if h : u = v then σ v else (φ ⟨u, Set.mem_compl_singleton_iff.mpr h⟩).1
    invFun := fun w => if h : w = σ v then v else (φ.symm ⟨w, Set.mem_compl_singleton_iff.mpr h⟩).1
    left_inv := fun u => by
      by_cases hu : u = v
      · simp [hu]
      · have hne : (φ ⟨u, Set.mem_compl_singleton_iff.mpr hu⟩).1 ≠ σ v :=
          (φ ⟨u, Set.mem_compl_singleton_iff.mpr hu⟩).2
        simp [hu, hne]
    right_inv := fun w => by
      by_cases hw : w = σ v
      · simp [hw]
      · have hne : (φ.symm ⟨w, Set.mem_compl_singleton_iff.mpr hw⟩).1 ≠ v :=
          (φ.symm ⟨w, Set.mem_compl_singleton_iff.mpr hw⟩).2
        simp [hw, hne]
  }, ?_⟩⟩
  intro a b
  by_cases ha : a = v <;> by_cases hb : b = v
  · simp only [Equiv.coe_fn_mk, dif_pos ha, dif_pos hb]
    rw [ha, hb]
    simp
  · simp only [Equiv.coe_fn_mk, dif_pos ha, dif_neg hb]
    rw [ha]
    exact ⟨fun h => (G.adj_comm _ _).mp ((hadj_iff ⟨b, Set.mem_compl_singleton_iff.mpr hb⟩).mpr
              ((H.adj_comm _ _).mp h)),
           fun h => (H.adj_comm _ _).mp ((hadj_iff ⟨b, Set.mem_compl_singleton_iff.mpr hb⟩).mp
              ((G.adj_comm _ _).mp h))⟩
  · simp only [Equiv.coe_fn_mk, dif_neg ha, dif_pos hb]
    rw [hb]
    exact (hadj_iff ⟨a, Set.mem_compl_singleton_iff.mpr ha⟩).symm
  · simp only [Equiv.coe_fn_mk, dif_neg ha, dif_neg hb]
    exact φ.map_rel_iff (a := ⟨a, Set.mem_compl_singleton_iff.mpr ha⟩)
      (b := ⟨b, Set.mem_compl_singleton_iff.mpr hb⟩)
