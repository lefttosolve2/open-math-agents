import FormalConjectures.ErdosProblems.«567»
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
Reduction `Erdos567.erdos_567.parts.i.R2` of Erdős Problem 567 ($Q_3$):
splits `IsRamseySizeLinear Q3` into the Erdős-Simonovits Turán bound `ex(N, Q3) = O(N^(8/5))`
and Ramsey size linearity of `Q3` restricted to dense core graphs (`δ(H) ≥ e(H)^(2/5)`).
-/

-- Credit: @perturbedmuffin

open SimpleGraph

namespace OMA.R_Erdos567_erdos_567_parts_i_R2

def H1 : Prop :=
  ∃ c : ℕ, ∀ (N : ℕ) (F : SimpleGraph (Fin N)),
    ¬ Erdos567.Q3.IsContained F → F.edgeSet.ncard ^ 5 ≤ c * N ^ 8

def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    (∀ v, 0 < H.degree v) →
    (∀ v, H.edgeSet.ncard ^ 2 ≤ H.degree v ^ 5) →
    (graphRamsey Erdos567.Q3 H : ℝ) ≤ c * H.edgeSet.ncard

lemma ramsey_complete_exists (a b : ℕ) :
    ∃ N : ℕ, ∀ C : SimpleGraph (Fin N),
      (completeGraph (Fin a)).IsContained C ∨ (completeGraph (Fin b)).IsContained Cᶜ := by
  induction a generalizing b with
  | zero =>
    exact ⟨0, fun _ => Or.inl ⟨⟨⟨Fin.elim0, fun {u} => Fin.elim0 u⟩, fun u => Fin.elim0 u⟩⟩⟩
  | succ a ih_a =>
    induction b with
    | zero =>
      exact ⟨0, fun _ => Or.inr ⟨⟨⟨Fin.elim0, fun {u} => Fin.elim0 u⟩, fun u => Fin.elim0 u⟩⟩⟩
    | succ b ih_b =>
      obtain ⟨N1, hN1⟩ := ih_a (b + 1)
      obtain ⟨N2, hN2⟩ := ih_b
      refine ⟨N1 + N2 + 1, fun C => ?_⟩
      classical
      let v0 : Fin (N1 + N2 + 1) := ⟨0, Nat.zero_lt_succ _⟩
      let R : Finset (Fin (N1 + N2 + 1)) := Finset.univ.erase v0
      let R1 : Finset (Fin (N1 + N2 + 1)) := R.filter (C.Adj v0)
      let R2 : Finset (Fin (N1 + N2 + 1)) := R.filter (fun x => ¬ C.Adj v0 x)
      have hR : R.card = N1 + N2 := by
        simp [R, Finset.card_erase_of_mem]
      have hsplit : R1.card + R2.card = N1 + N2 := by
        have h12 : R1.card + R2.card = R.card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
          congr 1
          ext x
          simp only [Finset.mem_union, Finset.mem_filter]
          tauto
        exact h12.trans hR
      by_cases h1 : N1 ≤ R1.card
      · let e : Fin N1 → Fin (N1 + N2 + 1) := fun i => (R1.equivFin.symm (Fin.castLE h1 i)).1
        have he_inj : Function.Injective e := by
          intro i j hij
          have hsub : R1.equivFin.symm (Fin.castLE h1 i) = R1.equivFin.symm (Fin.castLE h1 j) :=
            Subtype.ext hij
          have hcast := R1.equivFin.symm.injective hsub
          exact Fin.ext (by simpa using congrArg Fin.val hcast)
        have he_mem : ∀ i, e i ∈ R1 := fun i => (R1.equivFin.symm (Fin.castLE h1 i)).2
        have he_ne : ∀ i, e i ≠ v0 := fun i => (Finset.mem_erase.mp (Finset.mem_filter.mp (he_mem i)).1).1
        have he_adj : ∀ i, C.Adj v0 (e i) := fun i => (Finset.mem_filter.mp (he_mem i)).2
        rcases hN1 (C.comap e) with h | h
        · obtain ⟨φ⟩ := h
          refine Or.inl ⟨⟨⟨Fin.cases v0 (fun i => e (φ i)), ?_⟩, ?_⟩⟩
          · intro u v huv
            revert huv
            refine Fin.cases ?_ (fun i => ?_) u <;> refine Fin.cases ?_ (fun j => ?_) v <;> intro huv
            · exact (huv rfl).elim
            · exact he_adj (φ j)
            · exact (he_adj (φ i)).symm
            · exact φ.toHom.map_rel (fun h => huv (congrArg Fin.succ h))
          · intro u v huv
            revert huv
            refine Fin.cases ?_ (fun i => ?_) u <;> refine Fin.cases ?_ (fun j => ?_) v <;> intro huv
            · rfl
            · exact (he_ne (φ j) huv.symm).elim
            · exact (he_ne (φ i) huv).elim
            · exact congrArg Fin.succ (φ.injective (he_inj huv))
        · obtain ⟨ψ⟩ := h
          refine Or.inr ⟨⟨⟨fun i => e (ψ i), ?_⟩, fun i j hij => ψ.injective (he_inj hij)⟩⟩
          intro u v huv
          have hrel := ψ.toHom.map_rel huv
          rw [SimpleGraph.compl_adj] at hrel ⊢
          exact ⟨fun h => hrel.1 (he_inj h), hrel.2⟩
      · have h2 : N2 ≤ R2.card := by omega
        let e : Fin N2 → Fin (N1 + N2 + 1) := fun i => (R2.equivFin.symm (Fin.castLE h2 i)).1
        have he_inj : Function.Injective e := by
          intro i j hij
          have hsub : R2.equivFin.symm (Fin.castLE h2 i) = R2.equivFin.symm (Fin.castLE h2 j) :=
            Subtype.ext hij
          have hcast := R2.equivFin.symm.injective hsub
          exact Fin.ext (by simpa using congrArg Fin.val hcast)
        have he_mem : ∀ i, e i ∈ R2 := fun i => (R2.equivFin.symm (Fin.castLE h2 i)).2
        have he_ne : ∀ i, e i ≠ v0 := fun i => (Finset.mem_erase.mp (Finset.mem_filter.mp (he_mem i)).1).1
        have he_nadj : ∀ i, ¬ C.Adj v0 (e i) := fun i => (Finset.mem_filter.mp (he_mem i)).2
        rcases hN2 (C.comap e) with h | h
        · obtain ⟨φ⟩ := h
          refine Or.inl ⟨⟨⟨fun i => e (φ i), ?_⟩, fun i j hij => φ.injective (he_inj hij)⟩⟩
          intro u v huv
          exact φ.toHom.map_rel huv
        · obtain ⟨ψ⟩ := h
          refine Or.inr ⟨⟨⟨Fin.cases v0 (fun i => e (ψ i)), ?_⟩, ?_⟩⟩
          · intro u v huv
            revert huv
            refine Fin.cases ?_ (fun i => ?_) u <;> refine Fin.cases ?_ (fun j => ?_) v <;> intro huv
            · exact (huv rfl).elim
            · rw [SimpleGraph.compl_adj]
              exact ⟨(he_ne (ψ j)).symm, he_nadj (ψ j)⟩
            · rw [SimpleGraph.compl_adj]
              exact ⟨he_ne (ψ i), fun h => he_nadj (ψ i) h.symm⟩
            · have hrel := ψ.toHom.map_rel (fun h => huv (congrArg Fin.succ h))
              rw [SimpleGraph.compl_adj] at hrel ⊢
              exact ⟨fun h => hrel.1 (he_inj h), hrel.2⟩
          · intro u v huv
            revert huv
            refine Fin.cases ?_ (fun i => ?_) u <;> refine Fin.cases ?_ (fun j => ?_) v <;> intro huv
            · rfl
            · exact (he_ne (ψ j) huv.symm).elim
            · exact (he_ne (ψ i) huv).elim
            · exact congrArg Fin.succ (ψ.injective (he_inj huv))

lemma ramsey_set_nonempty {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    { n : ℕ | ∀ C : SimpleGraph (Fin n), G.IsContained C ∨ H.IsContained Cᶜ }.Nonempty := by
  obtain ⟨N, hN⟩ := ramsey_complete_exists (Fintype.card α) (Fintype.card β)
  refine ⟨N, fun C => ?_⟩
  let eα := Fintype.equivFin α
  let eβ := Fintype.equivFin β
  rcases hN C with h | h
  · obtain ⟨φ⟩ := h
    refine Or.inl ⟨⟨⟨fun a => φ (eα a), ?_⟩, fun a₁ a₂ h => eα.injective (φ.injective h)⟩⟩
    intro u v huv
    exact φ.toHom.map_rel (eα.injective.ne (G.ne_of_adj huv))
  · obtain ⟨ψ⟩ := h
    refine Or.inr ⟨⟨⟨fun b => ψ (eβ b), ?_⟩, fun b₁ b₂ h => eβ.injective (ψ.injective h)⟩⟩
    intro u v huv
    exact ψ.toHom.map_rel (eβ.injective.ne (H.ne_of_adj huv))

lemma ramsey_spec_of_le {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) {N : ℕ} (hN : graphRamsey G H ≤ N) :
    ∀ C : SimpleGraph (Fin N), G.IsContained C ∨ H.IsContained Cᶜ := by
  have hmem := Nat.sInf_mem (ramsey_set_nonempty G H)
  intro C
  rcases hmem (C.comap (Fin.castLE hN)) with h | h
  · obtain ⟨φ⟩ := h
    refine Or.inl ⟨⟨⟨fun a => Fin.castLE hN (φ a), ?_⟩, fun u v h => φ.injective (Fin.castLE_injective hN h)⟩⟩
    intro u v huv
    exact φ.toHom.map_rel huv
  · obtain ⟨ψ⟩ := h
    refine Or.inr ⟨⟨⟨fun b => Fin.castLE hN (ψ b), ?_⟩, fun u v h => ψ.injective (Fin.castLE_injective hN h)⟩⟩
    intro u v huv
    have hrel := ψ.toHom.map_rel huv
    rw [SimpleGraph.compl_adj] at hrel ⊢
    exact ⟨fun h => hrel.1 (Fin.castLE_injective hN h), hrel.2⟩

lemma extend_step {n N : ℕ} (H : SimpleGraph (Fin n)) (C : SimpleGraph (Fin N))
    [DecidableRel H.Adj] [DecidableRel C.Adj]
    (S : Finset (Fin N)) (k Δ : ℕ)
    (hdegS : ∀ x ∈ S, C.degree x ≤ Δ)
    (hcard : n + (k - 1) * Δ ≤ S.card)
    (U : Finset (Fin n)) (v0 : Fin n) (hv0 : v0 ∈ U)
    (hlow : (U.filter (H.Adj v0)).card < k)
    (f : (U.erase v0) → Fin N)
    (hf_inj : Function.Injective f)
    (hf_S : ∀ u, f u ∈ S)
    (hf_adj : ∀ u v, H.Adj u.1 v.1 → ¬ C.Adj (f u) (f v)) :
    ∃ g : U → Fin N, Function.Injective g ∧ (∀ u, g u ∈ S) ∧
      ∀ u v, H.Adj u.1 v.1 → ¬ C.Adj (g u) (g v) := by
  let U' := U.erase v0
  let used : Finset (Fin N) := Finset.univ.image f
  let nbrs : Finset { u : Fin n // u ∈ U' } := Finset.univ.filter (fun u => H.Adj v0 u.1)
  let bad : Finset (Fin N) := nbrs.biUnion (fun u => C.neighborFinset (f u))
  have hU'_lt : U'.card < n := by
    have hle : U.card ≤ n := by
      simpa using Finset.card_le_univ U
    have hpos : 0 < U.card := Finset.card_pos.mpr ⟨v0, hv0⟩
    rw [Finset.card_erase_of_mem hv0]
    omega
  have hused : used.card ≤ U'.card := by
    calc used.card ≤ (Finset.univ : Finset { u // u ∈ U' }).card := Finset.card_image_le
      _ = U'.card := by simp
  have hnbrs_le : nbrs.card ≤ k - 1 := by
    have hsub : nbrs.image Subtype.val ⊆ U.filter (H.Adj v0) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_of_mem_erase u.2, hu.2⟩
    have hcard_eq : (nbrs.image Subtype.val).card = nbrs.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hlt : nbrs.card < k := by
      rw [← hcard_eq]
      exact lt_of_le_of_lt (Finset.card_le_card hsub) hlow
    omega
  have hbad : bad.card ≤ (k - 1) * Δ := by
    calc bad.card
        ≤ ∑ u ∈ nbrs, (C.neighborFinset (f u)).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ nbrs, Δ := Finset.sum_le_sum (fun u _ => by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact hdegS (f u) (hf_S u))
      _ = nbrs.card * Δ := by simp
      _ ≤ (k - 1) * Δ := Nat.mul_le_mul_right Δ hnbrs_le
  have hforb : (used ∪ bad).card < S.card := by
    have hu_b : (used ∪ bad).card ≤ used.card + bad.card := Finset.card_union_le _ _
    omega
  have hne : (S \ (used ∪ bad)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : S ⊆ used ∪ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨y, hy⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_union] at hy
  have hyS : y ∈ S := hy.1
  have hy_not_used : y ∉ used := fun h => hy.2 (Or.inl h)
  have hy_not_bad : y ∉ bad := fun h => hy.2 (Or.inr h)
  let g : U → Fin N := fun u =>
    if h : u.1 = v0 then y else f ⟨u.1, Finset.mem_erase.mpr ⟨h, u.2⟩⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · intro u v huv
    by_cases hu : u.1 = v0 <;> by_cases hv : v.1 = v0
    · exact Subtype.ext (hu.trans hv.symm)
    · exfalso
      simp only [g, dif_pos hu, dif_neg hv] at huv
      exact hy_not_used (Finset.mem_image.mpr ⟨⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩, Finset.mem_univ _, huv.symm⟩)
    · exfalso
      simp only [g, dif_neg hu, dif_pos hv] at huv
      exact hy_not_used (Finset.mem_image.mpr ⟨⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩, Finset.mem_univ _, huv⟩)
    · simp only [g, dif_neg hu, dif_neg hv] at huv
      have hsub := hf_inj huv
      exact Subtype.ext (congrArg (fun x : { w : Fin n // w ∈ U.erase v0 } => x.1) hsub)
  · intro u
    by_cases hu : u.1 = v0
    · simp only [g, dif_pos hu]; exact hyS
    · simp only [g, dif_neg hu]; exact hf_S _
  · intro u v huv
    by_cases hu : u.1 = v0 <;> by_cases hv : v.1 = v0
    · rw [hu, hv] at huv
      exact (H.loopless.irrefl v0 huv).elim
    · simp only [g, dif_pos hu, dif_neg hv]
      intro hadj
      apply hy_not_bad
      refine Finset.mem_biUnion.mpr ⟨⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hu ▸ huv⟩
      · rw [SimpleGraph.mem_neighborFinset]
        exact hadj.symm
    · simp only [g, dif_neg hu, dif_pos hv]
      intro hadj
      apply hy_not_bad
      refine Finset.mem_biUnion.mpr ⟨⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hv ▸ huv.symm⟩
      · rw [SimpleGraph.mem_neighborFinset]
        exact hadj
    · simp only [g, dif_neg hu, dif_neg hv]
      exact hf_adj ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩ ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩ huv

lemma exists_core_and_extend_aux {n N : ℕ} (H : SimpleGraph (Fin n)) (C : SimpleGraph (Fin N))
    [DecidableRel H.Adj] [DecidableRel C.Adj]
    (S : Finset (Fin N)) (k Δ : ℕ)
    (hdegS : ∀ x ∈ S, C.degree x ≤ Δ)
    (hcard : n + (k - 1) * Δ ≤ S.card) :
    ∀ (t : ℕ) (U : Finset (Fin n)), U.card = t →
      ((∃ f : U → Fin N, Function.Injective f ∧ (∀ u, f u ∈ S) ∧
          ∀ u v, H.Adj u.1 v.1 → ¬ C.Adj (f u) (f v)) → H.IsContained Cᶜ) →
      ∃ U0 : Finset (Fin n),
        (∀ u ∈ U0, k ≤ (U0.filter (H.Adj u)).card) ∧
        ((∃ f : U0 → Fin N, Function.Injective f ∧ (∀ u, f u ∈ S) ∧
            ∀ u v, H.Adj u.1 v.1 → ¬ C.Adj (f u) (f v)) → H.IsContained Cᶜ) := by
  intro t
  induction t with
  | zero =>
    intro U hU hext
    refine ⟨U, fun u hu => ?_, hext⟩
    have := Finset.card_eq_zero.mp hU
    rw [this] at hu
    exact (Finset.notMem_empty u hu).elim
  | succ t ih =>
    intro U hU hext
    by_cases hcore : ∀ u ∈ U, k ≤ (U.filter (H.Adj u)).card
    · exact ⟨U, hcore, hext⟩
    · push Not at hcore
      obtain ⟨v0, hv0, hlow⟩ := hcore
      have hcard' : (U.erase v0).card = t := by
        rw [Finset.card_erase_of_mem hv0, hU]
        rfl
      refine ih (U.erase v0) hcard' ?_
      rintro ⟨f, hf_inj, hf_S, hf_adj⟩
      exact hext (extend_step H C S k Δ hdegS hcard U v0 hv0 hlow f hf_inj hf_S hf_adj)

lemma exists_core_and_extend {n N : ℕ} (H : SimpleGraph (Fin n)) (C : SimpleGraph (Fin N))
    [DecidableRel H.Adj] [DecidableRel C.Adj]
    (S : Finset (Fin N)) (k Δ : ℕ)
    (hdegS : ∀ x ∈ S, C.degree x ≤ Δ)
    (hcard : n + (k - 1) * Δ ≤ S.card) :
    ∃ U0 : Finset (Fin n),
      (∀ u ∈ U0, k ≤ (U0.filter (H.Adj u)).card) ∧
      ((∃ f : U0 → Fin N, Function.Injective f ∧ (∀ u, f u ∈ S) ∧
          ∀ u v, H.Adj u.1 v.1 → ¬ C.Adj (f u) (f v)) → H.IsContained Cᶜ) := by
  refine exists_core_and_extend_aux H C S k Δ hdegS hcard (Finset.univ : Finset (Fin n)).card Finset.univ rfl ?_
  rintro ⟨f, hf_inj, _, hf_adj⟩
  refine ⟨⟨⟨fun v => f ⟨v, Finset.mem_univ v⟩, ?_⟩, ?_⟩⟩
  · intro u v huv
    rw [SimpleGraph.compl_adj]
    refine ⟨fun h => H.ne_of_adj huv ?_, hf_adj ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ huv⟩
    exact congrArg Subtype.val (hf_inj h)
  · intro u v h
    exact congrArg Subtype.val (hf_inj h)

theorem main : H1 → H2 → type_of% @Erdos567.erdos_567.parts.i := by
  rintro ⟨c1, hc1⟩ ⟨c2, hc2_pos, hc2⟩
  let M : ℕ := max (Nat.ceil c2) (512 * c1 + 4) + 1
  let K : ℕ := 2 * M
  have hM_ge_c2 : c2 ≤ (M : ℝ) := by
    have h1 : c2 ≤ (Nat.ceil c2 : ℝ) := Nat.le_ceil c2
    have h2 : Nat.ceil c2 ≤ M := by omega
    exact le_trans h1 (Nat.cast_le.mpr h2)
  have hM_ge_c1 : 512 * c1 + 4 ≤ M := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have : 0 < K := by omega
    exact_mod_cast this
  refine ⟨(K : ℝ), hK_pos, ?_⟩
  intro n H hdecH hdegH
  let m : ℕ := H.edgeSet.ncard
  have hm_eq : m = H.edgeFinset.card := by
    simp only [m, ← SimpleGraph.coe_edgeFinset]
    exact Set.ncard_coe_finset H.edgeFinset
  suffices hnat : graphRamsey Erdos567.Q3 H ≤ K * m by
    have hreal : (graphRamsey Erdos567.Q3 H : ℝ) ≤ ((K * m : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    simpa [m, Nat.cast_mul] using hreal
  apply Nat.sInf_le
  change ∀ C : SimpleGraph (Fin (K * m)), Erdos567.Q3.IsContained C ∨ H.IsContained Cᶜ
  intro C
  by_cases hm0 : m = 0
  · refine Or.inr ?_
    have hn0 : IsEmpty (Fin n) := by
      refine ⟨fun v => ?_⟩
      have hpos := hdegH v
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hpos
      obtain ⟨w, hw⟩ := hpos
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hmem : s(v, w) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hw
      have hcard_pos : 0 < H.edgeFinset.card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    exact ⟨⟨⟨fun v => (hn0.false v).elim, fun {u} => (hn0.false u).elim⟩, fun u => (hn0.false u).elim⟩⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hn_le : n ≤ 2 * m := by
    have hsum := H.sum_degrees_eq_twice_card_edges
    have h1 : n ≤ ∑ v : Fin n, H.degree v := by
      calc n = ∑ _v : Fin n, 1 := by simp
        _ ≤ ∑ v : Fin n, H.degree v := Finset.sum_le_sum (fun v _ => hdegH v)
    omega
  by_cases hQ : Erdos567.Q3.IsContained C
  · exact Or.inl hQ
  refine Or.inr ?_
  classical
  let N : ℕ := K * m
  have hN_pos : 0 < N := by
    have : 0 < K := by omega
    exact Nat.mul_pos this hm_pos
  have hN_eq : N = 2 * M * m := by simp [N, K, Nat.mul_assoc]
  let eC : ℕ := C.edgeFinset.card
  have heC_eq : C.edgeSet.ncard = eC := by
    simp only [eC, ← SimpleGraph.coe_edgeFinset]
    exact Set.ncard_coe_finset C.edgeFinset
  have heC_bound : eC ^ 5 ≤ c1 * N ^ 8 := by
    rw [← heC_eq]
    exact hc1 N C hQ
  let Δ : ℕ := (4 * eC) / N
  let S : Finset (Fin N) := Finset.univ.filter (fun x => C.degree x ≤ Δ)
  let T : Finset (Fin N) := Finset.univ.filter (fun x => ¬ C.degree x ≤ Δ)
  have hST : S.card + T.card = N := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    have hunion : S ∪ T = Finset.univ := by
      ext x
      simp [S, T]
      exact le_or_gt (C.degree x) Δ
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  have hT_le : T.card ≤ M * m := by
    have hsumT : T.card * (4 * eC + 1) ≤ 2 * N * eC := by
      calc T.card * (4 * eC + 1)
          = ∑ _x ∈ T, (4 * eC + 1) := by simp
        _ ≤ ∑ x ∈ T, N * C.degree x := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            have hgt : Δ < C.degree x := Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2
            have hstep : 4 * eC < N * (Δ + 1) := Nat.lt_mul_div_succ (4 * eC) hN_pos
            have hle : N * (Δ + 1) ≤ N * C.degree x := Nat.mul_le_mul_left N hgt
            omega
        _ = N * ∑ x ∈ T, C.degree x := by rw [Finset.mul_sum]
        _ ≤ N * ∑ x : Fin N, C.degree x := by
            exact Nat.mul_le_mul_left N (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
        _ = N * (2 * eC) := by rw [C.sum_degrees_eq_twice_card_edges]
        _ = 2 * N * eC := by ring
    by_cases he0 : eC = 0
    · rw [he0] at hsumT
      omega
    · have he_pos : 0 < 4 * eC := by omega
      have h1 : 4 * eC * T.card ≤ 4 * eC * (M * m) := by
        have h2 : T.card * (4 * eC) ≤ T.card * (4 * eC + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        calc 4 * eC * T.card = T.card * (4 * eC) := by ring
          _ ≤ 2 * N * eC := le_trans h2 hsumT
          _ = 4 * eC * (M * m) := by rw [hN_eq]; ring
      exact Nat.le_of_mul_le_mul_left h1 he_pos
  have hS_ge : M * m ≤ S.card := by
    have hN2 : N = 2 * (M * m) := by rw [hN_eq]; ring
    omega
  have hex_k : ∃ t : ℕ, m ^ 2 ≤ t ^ 5 := ⟨m, by
    have : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m hm_pos
    calc m ^ 2 = m ^ 2 * 1 := (mul_one _).symm
      _ ≤ m ^ 2 * m ^ 3 := Nat.mul_le_mul_left _ this
      _ = m ^ 5 := by ring⟩
  let k : ℕ := Nat.find hex_k
  have hk_ge : m ^ 2 ≤ k ^ 5 := Nat.find_spec hex_k
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk_ge
    have : 0 < m ^ 2 := by positivity
    omega
  have hk_pred : (k - 1) ^ 5 ≤ m ^ 2 := by
    have hlt : k - 1 < k := by omega
    exact le_of_lt (Nat.lt_of_not_ge (Nat.find_min hex_k hlt))
  have hΔ_pow : Δ ^ 5 ≤ 1024 * c1 * N ^ 3 := by
    have hNΔ : N * Δ ≤ 4 * eC := Nat.mul_div_le (4 * eC) N
    have hpow : (N * Δ) ^ 5 ≤ (4 * eC) ^ 5 := Nat.pow_le_pow_left hNΔ 5
    have hmul : N ^ 5 * Δ ^ 5 ≤ N ^ 5 * (1024 * c1 * N ^ 3) := by
      calc N ^ 5 * Δ ^ 5 = (N * Δ) ^ 5 := by ring
        _ ≤ (4 * eC) ^ 5 := hpow
        _ = 1024 * eC ^ 5 := by ring
        _ ≤ 1024 * (c1 * N ^ 8) := Nat.mul_le_mul_left 1024 heC_bound
        _ = N ^ 5 * (1024 * c1 * N ^ 3) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hN_pos)
  have hkΔ_le : (k - 1) * Δ ≤ (M - 2) * m := by
    have hpow5 : ((k - 1) * Δ) ^ 5 ≤ ((M - 2) * m) ^ 5 := by
      have hM_pow : 8192 * c1 * M ^ 3 ≤ (M - 2) ^ 5 := by
        have h2M : M ≤ 2 * (M - 2) := by omega
        have hM2 : 262144 * c1 ≤ M ^ 2 := by
          by_cases hc0 : c1 = 0
          · simp [hc0]
          · have h1 : 512 * c1 ≤ M := by omega
            have h2 : (512 * c1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left h1 2
            have hc1_le : c1 ≤ c1 ^ 2 := Nat.le_self_pow (by norm_num) c1
            calc 262144 * c1 ≤ 262144 * c1 ^ 2 := Nat.mul_le_mul_left _ hc1_le
              _ = (512 * c1) ^ 2 := by ring
              _ ≤ M ^ 2 := h2
        have h32 : 32 * (8192 * c1 * M ^ 3) ≤ 32 * (M - 2) ^ 5 := by
          calc 32 * (8192 * c1 * M ^ 3) = (262144 * c1) * M ^ 3 := by ring
            _ ≤ M ^ 2 * M ^ 3 := Nat.mul_le_mul_right _ hM2
            _ = M ^ 5 := by ring
            _ ≤ (2 * (M - 2)) ^ 5 := Nat.pow_le_pow_left h2M 5
            _ = 32 * (M - 2) ^ 5 := by ring
        omega
      calc ((k - 1) * Δ) ^ 5 = (k - 1) ^ 5 * Δ ^ 5 := by ring
        _ ≤ m ^ 2 * (1024 * c1 * N ^ 3) := Nat.mul_le_mul hk_pred hΔ_pow
        _ = 8192 * c1 * M ^ 3 * m ^ 5 := by rw [hN_eq]; ring
        _ ≤ (M - 2) ^ 5 * m ^ 5 := Nat.mul_le_mul_right _ hM_pow
        _ = ((M - 2) * m) ^ 5 := by ring
    by_contra hgt
    have hlt : (M - 2) * m < (k - 1) * Δ := Nat.lt_of_not_ge hgt
    have := Nat.pow_lt_pow_left hlt (by norm_num : 5 ≠ 0)
    omega
  have hcard_S : n + (k - 1) * Δ ≤ S.card := by
    have hM2 : 2 * m + (M - 2) * m = M * m := by
      have : 2 ≤ M := by omega
      calc 2 * m + (M - 2) * m = (2 + (M - 2)) * m := by ring
        _ = M * m := by rw [Nat.add_sub_of_le this]
    omega
  have hdegS : ∀ x ∈ S, C.degree x ≤ Δ := fun x hx => (Finset.mem_filter.mp hx).2
  obtain ⟨U0, hU0_core, hU0_ext⟩ := exists_core_and_extend H C S k Δ hdegS hcard_S
  apply hU0_ext
  by_cases hU0_empty : U0 = ∅
  · refine ⟨fun u => (Finset.notMem_empty u.1 (hU0_empty ▸ u.2)).elim, ?_, ?_, ?_⟩
    · intro u; exact (Finset.notMem_empty u.1 (hU0_empty ▸ u.2)).elim
    · intro u; exact (Finset.notMem_empty u.1 (hU0_empty ▸ u.2)).elim
    · intro u; exact (Finset.notMem_empty u.1 (hU0_empty ▸ u.2)).elim
  let n0 : ℕ := U0.card
  let eU : Fin n0 ≃ { u : Fin n // u ∈ U0 } := U0.equivFin.symm
  let H0 : SimpleGraph (Fin n0) := H.comap (fun i => (eU i).1)
  have hH0_deg : ∀ i : Fin n0, H0.degree i = (U0.filter (H.Adj (eU i).1)).card := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j _ => (eU j).1) ?_ ?_ ?_
    · intro j hj
      rw [SimpleGraph.mem_neighborFinset] at hj
      rw [Finset.mem_filter]
      exact ⟨(eU j).2, hj⟩
    · intro j1 _ j2 _ h
      exact eU.injective (Subtype.ext h)
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨eU.symm ⟨w, hw.1⟩, ?_, ?_⟩
      · rw [SimpleGraph.mem_neighborFinset]
        show H.Adj (eU i).1 (eU (eU.symm ⟨w, hw.1⟩)).1
        simpa using hw.2
      · simp
  have hH0_deg_ge : ∀ i : Fin n0, k ≤ H0.degree i := fun i => by
    rw [hH0_deg i]
    exact hU0_core (eU i).1 (eU i).2
  have hH0_edges_le : H0.edgeSet.ncard ≤ m := by
    let φ0 : H0.Copy H := ⟨⟨fun i => (eU i).1, fun {_ _} h => h⟩, fun i j h => eU.injective (Subtype.ext h)⟩
    have hinj : Function.Injective (Sym2.map (fun i => (eU i).1)) :=
      Sym2.map.injective (fun i j h => eU.injective (Subtype.ext h))
    have hmap : Set.MapsTo (Sym2.map (fun i => (eU i).1)) H0.edgeSet H.edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        simpa [SimpleGraph.mem_edgeSet, H0] using he
    exact Set.ncard_le_ncard_of_injOn (Sym2.map (fun i => (eU i).1)) hmap hinj.injOn (Set.toFinite H.edgeSet)
  have hramsey_H0 : (graphRamsey Erdos567.Q3 H0 : ℝ) ≤ c2 * H0.edgeSet.ncard := by
    refine hc2 n0 H0 (fun i => lt_of_lt_of_le hk_pos (hH0_deg_ge i)) (fun i => ?_)
    calc H0.edgeSet.ncard ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hH0_edges_le 2
      _ ≤ k ^ 5 := hk_ge
      _ ≤ H0.degree i ^ 5 := Nat.pow_le_pow_left (hH0_deg_ge i) 5
  have hramsey_le_S : graphRamsey Erdos567.Q3 H0 ≤ S.card := by
    have h1 : (graphRamsey Erdos567.Q3 H0 : ℝ) ≤ (S.card : ℝ) := by
      calc (graphRamsey Erdos567.Q3 H0 : ℝ)
          ≤ c2 * (H0.edgeSet.ncard : ℝ) := hramsey_H0
        _ ≤ c2 * (m : ℝ) := by
            exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hH0_edges_le) (le_of_lt hc2_pos)
        _ ≤ (M : ℝ) * (m : ℝ) := by
            exact mul_le_mul_of_nonneg_right hM_ge_c2 (Nat.cast_nonneg m)
        _ = ((M * m : ℕ) : ℝ) := by rw [Nat.cast_mul]
        _ ≤ (S.card : ℝ) := Nat.cast_le.mpr hS_ge
    exact Nat.cast_le.mp h1
  let eS : Fin S.card ≃ { x : Fin N // x ∈ S } := S.equivFin.symm
  let D : SimpleGraph (Fin S.card) := C.comap (fun i => (eS i).1)
  rcases ramsey_spec_of_le Erdos567.Q3 H0 hramsey_le_S D with h | h
  · obtain ⟨φQ⟩ := h
    exfalso
    apply hQ
    refine ⟨⟨⟨fun a => (eS (φQ a)).1, ?_⟩, fun a b h => φQ.injective (eS.injective (Subtype.ext h))⟩⟩
    intro u v huv
    exact φQ.toHom.map_rel huv
  · obtain ⟨ψH⟩ := h
    refine ⟨fun u => (eS (ψH (eU.symm u))).1, ?_, ?_, ?_⟩
    · intro u v h
      exact eU.symm.injective (ψH.injective (eS.injective (Subtype.ext h)))
    · intro u
      exact (eS (ψH (eU.symm u))).2
    · intro u v huv
      have hadj0 : H0.Adj (eU.symm u) (eU.symm v) := by
        show H.Adj (eU (eU.symm u)).1 (eU (eU.symm v)).1
        simpa using huv
      have hrel := ψH.toHom.map_rel hadj0
      rw [SimpleGraph.compl_adj] at hrel
      exact hrel.2

end OMA.R_Erdos567_erdos_567_parts_i_R2
