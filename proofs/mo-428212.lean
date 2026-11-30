import OMAStatements.S_mo_428212
import Mathlib

open Finset

open scoped Classical in
private theorem hallCard {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ} (hd0 : 0 < d)
    (hd : ∀ v, #(univ.filter (G.Adj v)) = d) (S : Finset V) :
    #S ≤ #(S.biUnion fun a => univ.filter (G.Adj a)) := by
  set T := S.biUnion fun a => univ.filter (G.Adj a)
  have h1 : ∀ a ∈ S, #(univ.filter (G.Adj a)) = ∑ b ∈ T, if G.Adj a b then 1 else 0 := by
    intro a ha
    rw [Finset.sum_boole]
    congr 1
    ext b
    simp only [mem_filter, mem_univ, true_and, T, mem_biUnion]
    exact ⟨fun h => ⟨⟨a, ha, by simpa using h⟩, h⟩, fun h => h.2⟩
  have h2 : ∀ b ∈ T, (∑ a ∈ S, if G.Adj a b then 1 else 0) ≤ #(univ.filter (G.Adj b)) := by
    intro b _
    rw [Finset.sum_boole]
    exact card_le_card fun a ha => by
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact ha.2.symm
  have e1 : d * #S = ∑ a ∈ S, ∑ b ∈ T, if G.Adj a b then 1 else 0 := by
    rw [← Finset.sum_congr rfl h1, Finset.sum_congr rfl fun a _ => hd a]
    simp [mul_comm]
  have e2 : (∑ b ∈ T, ∑ a ∈ S, if G.Adj a b then 1 else 0) ≤ d * #T := by
    calc _ ≤ ∑ b ∈ T, #(univ.filter (G.Adj b)) := Finset.sum_le_sum h2
      _ = d * #T := by rw [Finset.sum_congr rfl fun b _ => hd b]; simp [mul_comm]
  rw [Finset.sum_comm] at e1
  exact Nat.le_of_mul_le_mul_left (e1 ▸ e2) hd0

open scoped Classical in
private theorem matching {V : Type} [Fintype V] {G : SimpleGraph V} (c : V → Bool)
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) {d : ℕ} (hd0 : 0 < d)
    (hd : ∀ v, #(univ.filter (G.Adj v)) = d) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ v, ∃! w, H.Adj v w := by
  obtain ⟨f, finj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun x : {v // c v = false} => univ.filter (G.Adj x.1))).1 (by
      intro s
      calc #s = #(s.map (Function.Embedding.subtype _)) := (card_map _).symm
        _ ≤ _ := hallCard hd0 hd _
        _ ≤ _ := card_le_card (by
          intro x hx
          simp only [mem_biUnion, mem_map, Function.Embedding.coe_subtype, mem_filter,
            mem_univ, true_and] at hx ⊢
          obtain ⟨a, ⟨b, hb, rfl⟩, hab⟩ := hx
          exact ⟨b, hb, hab⟩))
  simp only [mem_filter, mem_univ, true_and] at hf
  set g : V → V := fun v => if h : c v = false then f ⟨v, h⟩ else v with hg
  set A := univ.filter fun v => c v = false
  set B := univ.filter fun v => c v = true
  have gA : ∀ v (h : c v = false), g v = f ⟨v, h⟩ := fun v h => by simp [hg, h]
  have gadj : ∀ v, c v = false → G.Adj v (g v) := fun v h => gA v h ▸ hf ⟨v, h⟩
  have gB : ∀ v, c v = false → c (g v) = true := by
    intro v h
    have := hc _ _ (gadj v h)
    rw [h] at this
    simpa using this.symm
  have ginj : Set.InjOn g A := by
    intro a ha b hb e
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, A] at ha hb
    rw [gA a ha, gA b hb] at e
    exact congrArg Subtype.val (finj e)
  have hsub : A.image g ⊆ B := by
    intro x hx
    simp only [mem_image, mem_filter, mem_univ, true_and, A, B] at hx ⊢
    obtain ⟨a, ha, rfl⟩ := hx
    exact gB a ha
  have hBA : #B ≤ #A := by
    refine (hallCard hd0 hd B).trans (card_le_card ?_)
    intro x hx
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, A, B] at hx ⊢
    obtain ⟨b, hb, hbx⟩ := hx
    have := hc _ _ hbx
    rw [hb] at this
    simpa using this.symm
  have himg : A.image g = B := eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn ginj]; exact hBA)
  refine ⟨SimpleGraph.fromRel fun u v => c u = false ∧ g u = v, ?_, ?_⟩
  · intro u v h
    rw [SimpleGraph.fromRel_adj] at h
    rcases h.2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact gadj u h1
    · exact (gadj v h1).symm
  · intro v
    simp only [SimpleGraph.fromRel_adj]
    by_cases hv : c v = false
    · refine ⟨g v, ⟨(gadj v hv).ne, Or.inl ⟨hv, rfl⟩⟩, ?_⟩
      rintro w ⟨_, ⟨_, h⟩ | ⟨h1, h2⟩⟩
      · exact h.symm
      · have := gB w h1
        rw [h2, hv] at this
        exact absurd this (by simp)
    · have hv' : c v = true := by simpa using hv
      have : v ∈ A.image g := by rw [himg]; simp [B, hv']
      simp only [mem_image, mem_filter, mem_univ, true_and, A] at this
      obtain ⟨a, ha, rfl⟩ := this
      refine ⟨a, ⟨(gadj a ha).ne.symm, Or.inr ⟨ha, rfl⟩⟩, ?_⟩
      rintro w ⟨_, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
      · exact absurd h1 hv
      · exact ginj (by simp [A, h1]) (by simp [A, ha]) h2

open scoped Classical in
private theorem decomp {V : Type} [Fintype V] (c : V → Bool) : ∀ (d : ℕ) (G : SimpleGraph V),
    (∀ u v, G.Adj u v → c u ≠ c v) → (∀ v, #(univ.filter (G.Adj v)) = d) →
    ∃ H : Fin d → SimpleGraph V, (∀ i, H i ≤ G) ∧ (∀ i v, ∃! w, (H i).Adj v w) ∧
      ∀ u v, G.Adj u v → ∃! i, (H i).Adj u v := by
  intro d
  induction d with
  | zero =>
    intro G _ hd
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun u v h => ?_⟩
    have : v ∈ univ.filter (G.Adj u) := by simp [h]
    rw [card_eq_zero.1 (hd u)] at this
    simp at this
  | succ d ih =>
    intro G hc hd
    obtain ⟨H0, hH0, hm⟩ := matching c hc (Nat.succ_pos d) hd
    have hc' : ∀ u v, (G \ H0).Adj u v → c u ≠ c v := fun u v h => hc u v h.1
    have hd' : ∀ v, #(univ.filter ((G \ H0).Adj v)) = d := by
      intro v
      obtain ⟨w, hw, hwu⟩ := hm v
      have : univ.filter ((G \ H0).Adj v) = (univ.filter (G.Adj v)).erase w := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_erase, SimpleGraph.sdiff_adj]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun e => h2 (e ▸ hw), h1⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h2, fun h => h1 (hwu x h)⟩
      rw [this, card_erase_of_mem (by simpa using hH0 hw), hd v]
      rfl
    obtain ⟨H', hle, hpm, hu⟩ := ih (G \ H0) hc' (fun v => by convert hd' v)
    refine ⟨Fin.cases H0 H', ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hH0
      | succ j => exact (hle j).trans sdiff_le
    · intro i
      cases i using Fin.cases with
      | zero => exact hm
      | succ j => exact hpm j
    · intro u v h
      by_cases h0 : H0.Adj u v
      · refine ⟨0, h0, fun i hi => ?_⟩
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact absurd h0 (hle j hi).2
      · obtain ⟨j, hj, hju⟩ := hu u v ⟨h, h0⟩
        refine ⟨j.succ, hj, fun i hi => ?_⟩
        cases i using Fin.cases with
        | zero => exact absurd hi h0
        | succ j' => exact congrArg Fin.succ (hju j' hi)

theorem OMA.solution : type_of% @OMA.S_mo_428212.main := by
  intro V _ _ G _ hcol
  obtain ⟨C⟩ := hcol
  have hc : ∀ u v, G.Adj u v → decide (C u = 0) ≠ decide (C v = 0) := by
    intro u v h
    have := C.valid h
    generalize C u = a at this ⊢
    generalize C v = b at this ⊢
    revert a b
    decide
  constructor
  · rintro ⟨d, hd⟩
    classical
    obtain ⟨H, hle, hpm, hu⟩ := decomp (fun v => decide (C v = 0)) d G hc (by
      intro v
      rw [← hd v, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
      congr 1
      ext x
      simp)
    refine ⟨d, fun i =>
      { verts := Set.univ, Adj := (H i).Adj, adj_sub := fun h => hle i h,
        edge_vert := fun _ => Set.mem_univ _, symm := (H i).symm }, fun i => ?_, fun u v h => hu u v h⟩
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    exact hpm i
  · rintro ⟨k, M, hM, hu⟩
    refine ⟨k, fun v => ?_⟩
    have hp : ∀ i, ∃! w, (M i).Adj v w := fun i =>
      SimpleGraph.Subgraph.isPerfectMatching_iff.1 (hM i) v
    rw [← G.card_neighborFinset_eq_degree]
    symm
    rw [← Finset.card_fin k]
    refine Finset.card_bij (fun i _ => (hp i).choose) (fun i _ => ?_) (fun i _ j _ e => ?_)
      (fun w hw => ?_)
    · rw [SimpleGraph.mem_neighborFinset]
      exact (M i).adj_sub (hp i).choose_spec.1
    · have hi := (hp i).choose_spec.1
      have hj := (hp j).choose_spec.1
      rw [← e] at hj
      exact (hu v _ ((M i).adj_sub hi)).unique hi hj
    · rw [SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨i, hi, _⟩ := hu v w hw
      exact ⟨i, mem_univ _, ((hp i).choose_spec.2 w hi).symm⟩
