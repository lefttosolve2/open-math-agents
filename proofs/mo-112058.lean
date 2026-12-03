import OMAStatements.S_mo_112058
import Mathlib
open OMA.S_mo_112058
namespace OMA.Sol
open Classical

lemma hsub {V : Type*} [Fintype V] (Y : Set V) (P : V → Prop) :
    (Finset.univ.filter (fun v : ↥Yᶜ => P v)).card + {v | P v ∧ v ∈ Y}.ncard = {v | P v}.ncard := by
  have h1 : {v | P v ∧ v ∉ Y} = Subtype.val '' {w : ↥Yᶜ | P w} := by
    ext v; simp
  have h2 : (Finset.univ.filter (fun v : ↥Yᶜ => P v)).card = {v | P v ∧ v ∉ Y}.ncard := by
    rw [h1, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
    simp
  rw [h2, ← Set.ncard_union_eq]
  · congr 1; ext v; by_cases h : v ∈ Y <;> simp [h]
  · rw [Set.disjoint_left]; intro v h h'; exact h.2 h'.2

lemma up {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Set V)
    (hb : G.IsBipartiteWith A B) (hu : A ∪ B = Set.univ) (Y : Set V) :
    ∃ X : Set V, X ⊆ A ∧ (((G.induce Yᶜ).oddComponents).ncard : ℤ) - (Y.ncard : ℤ)
      ≤ (B.ncard : ℤ) - (A.ncard : ℤ) + 2 * ((X.ncard : ℤ) - ((Gam G X).ncard : ℤ)) := by
  set G' := G.induce Yᶜ with hG'
  have hAB : ∀ v, (v ∈ A ∧ v ∉ B) ∨ (v ∈ B ∧ v ∉ A) := by
    intro v
    have : v ∈ A ∪ B := by rw [hu]; trivial
    have hd := hb.1
    rcases this with h | h
    · left; exact ⟨h, fun h' => Set.disjoint_left.mp hd h h'⟩
    · right; exact ⟨h, fun h' => Set.disjoint_left.mp hd h' h⟩
  let a : G'.ConnectedComponent → ℕ := fun c =>
    (Finset.univ.filter (fun v : ↥Yᶜ => (v:V) ∈ A ∧ G'.connectedComponentMk v = c)).card
  let b : G'.ConnectedComponent → ℕ := fun c =>
    (Finset.univ.filter (fun v : ↥Yᶜ => (v:V) ∈ B ∧ G'.connectedComponentMk v = c)).card
  let S : Finset G'.ConnectedComponent := Finset.univ.filter (fun c => b c < a c)
  let FA : Finset ↥Yᶜ := Finset.univ.filter (fun v : ↥Yᶜ => (v:V) ∈ A ∧ G'.connectedComponentMk v ∈ S)
  let FB : Finset ↥Yᶜ := Finset.univ.filter (fun v : ↥Yᶜ => (v:V) ∈ B ∧ G'.connectedComponentMk v ∈ S)
  have hFA : FA.card = ∑ c ∈ S, a c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun v : ↥Yᶜ => G'.connectedComponentMk v) (t := S)]
    · apply Finset.sum_congr rfl
      intro c hc
      simp only [a, FA, Finset.filter_filter]
      congr 1; apply Finset.filter_congr; intro v _
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hc⟩, h2⟩
    · intro v hv; simp [FA] at hv; exact hv.2
  have hFB : FB.card = ∑ c ∈ S, b c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun v : ↥Yᶜ => G'.connectedComponentMk v) (t := S)]
    · apply Finset.sum_congr rfl
      intro c hc
      simp only [b, FB, Finset.filter_filter]
      congr 1; apply Finset.filter_congr; intro v _
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hc⟩, h2⟩
    · intro v hv; simp [FB] at hv; exact hv.2
  have hsA : ∑ c, a c = (Finset.univ.filter (fun v : ↥Yᶜ => (v:V) ∈ A)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun v : ↥Yᶜ => G'.connectedComponentMk v) (t := Finset.univ)
      (s := Finset.univ.filter (fun v : ↥Yᶜ => (v:V) ∈ A)) (by simp)]
    apply Finset.sum_congr rfl
    intro c _
    simp only [a, Finset.filter_filter]
  have hsB : ∑ c, b c = (Finset.univ.filter (fun v : ↥Yᶜ => (v:V) ∈ B)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun v : ↥Yᶜ => G'.connectedComponentMk v) (t := Finset.univ)
      (s := Finset.univ.filter (fun v : ↥Yᶜ => (v:V) ∈ B)) (by simp)]
    apply Finset.sum_congr rfl
    intro c _
    simp only [b, Finset.filter_filter]
  have hA : (Finset.univ.filter (fun v : ↥Yᶜ => (v:V) ∈ A)).card + {v | v ∈ A ∧ v ∈ Y}.ncard = A.ncard :=
    hsub Y (fun v => v ∈ A)
  have hB : (Finset.univ.filter (fun v : ↥Yᶜ => (v:V) ∈ B)).card + {v | v ∈ B ∧ v ∈ Y}.ncard = B.ncard :=
    hsub Y (fun v => v ∈ B)
  set X : Set V := Subtype.val '' (FA : Set ↥Yᶜ) with hX
  have hXc : X.ncard = FA.card := by
    rw [hX, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  have hXA : X ⊆ A := by
    rintro x ⟨u, hu', rfl⟩
    simp [FA] at hu'; exact hu'.1
  have hGam : Gam G X ⊆ {v | v ∈ B ∧ v ∈ Y} ∪ Subtype.val '' (FB : Set ↥Yᶜ) := by
    rintro v ⟨x, ⟨u, hu', rfl⟩, hadj⟩
    simp only [FA, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hu'
    have hvB : v ∈ B := by
      rcases hb.2 hadj with h | h
      · exact h.2
      · exact absurd h.1 (fun h' => Set.disjoint_left.mp hb.1 hu'.1 h')
    by_cases hv : v ∈ Y
    · left; exact ⟨hvB, hv⟩
    · right
      refine ⟨⟨v, hv⟩, ?_, rfl⟩
      simp only [FB, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      refine ⟨hvB, ?_⟩
      have : G'.Adj u ⟨v, hv⟩ := by simpa [hG'] using hadj
      rw [← SimpleGraph.ConnectedComponent.eq.mpr this.reachable]; exact hu'.2
  have hY : Y.ncard = {v | v ∈ A ∧ v ∈ Y}.ncard + {v | v ∈ B ∧ v ∈ Y}.ncard := by
    have e : Y = {v | v ∈ A ∧ v ∈ Y} ∪ {v | v ∈ B ∧ v ∈ Y} := by
      ext v; simp only [Set.mem_setOf_eq, Set.mem_union]; rcases hAB v with h | h <;> tauto
    have hd : Disjoint {v | v ∈ A ∧ v ∈ Y} {v | v ∈ B ∧ v ∈ Y} := by
      rw [Set.disjoint_left]; intro v h h'; exact Set.disjoint_left.mp hb.1 h.1 h'.1
    calc Y.ncard = ({v | v ∈ A ∧ v ∈ Y} ∪ {v | v ∈ B ∧ v ∈ Y}).ncard := congrArg Set.ncard e
      _ = _ := Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)
  have hab : ∀ c, a c + b c = c.supp.ncard := by
    intro c
    have e1 : c.supp.ncard = (Finset.univ.filter (fun v : ↥Yᶜ => G'.connectedComponentMk v = c)).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v
      simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
    have e2 : (Finset.univ.filter (fun v : ↥Yᶜ => G'.connectedComponentMk v = c)) =
        (Finset.univ.filter (fun v : ↥Yᶜ => (v:V) ∈ A ∧ G'.connectedComponentMk v = c)) ∪
        (Finset.univ.filter (fun v : ↥Yᶜ => (v:V) ∈ B ∧ G'.connectedComponentMk v = c)) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rcases hAB v with h | h <;> tauto
    have hd : Disjoint (Finset.univ.filter (fun v : ↥Yᶜ => (v:V) ∈ A ∧ G'.connectedComponentMk v = c))
        (Finset.univ.filter (fun v : ↥Yᶜ => (v:V) ∈ B ∧ G'.connectedComponentMk v = c)) := by
      rw [Finset.disjoint_left]; intro v h h'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h h'
      exact Set.disjoint_left.mp hb.1 h.1 h'.1
    rw [e1, e2]
    first
      | exact (Finset.card_union_of_disjoint hd).symm
      | exact (Finset.card_union_eq_card_add_card.2 hd).symm
      | (rw [Finset.card_union_of_disjoint hd])
  have hodd : ((G'.oddComponents).ncard : ℤ) ≤ ∑ c, |(a c:ℤ) - b c| := by
    have : (G'.oddComponents).ncard = (Finset.univ.filter (fun c : G'.ConnectedComponent => Odd c.supp.ncard)).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext c; simp [SimpleGraph.oddComponents]
    rw [this, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    push_cast
    apply Finset.sum_le_sum; intro c _
    split_ifs with h
    · rw [← hab c] at h
      obtain ⟨k, hk⟩ := h
      have : (a c:ℤ) - b c ≠ 0 := by omega
      exact Int.one_le_abs this
    · exact abs_nonneg _
  have hSum : ∑ c, |(a c:ℤ) - b c| = ∑ c, ((b c:ℤ) - a c) + 2 * ∑ c ∈ S, ((a c:ℤ) - b c) := by
    have : ∑ c, |(a c:ℤ) - b c| = ∑ c, (((b c:ℤ) - a c) + 2 * (if b c < a c then ((a c:ℤ) - b c) else 0)) := by
      apply Finset.sum_congr rfl; intro c _
      split_ifs with h
      · rw [abs_of_pos (by omega)]; ring
      · rw [abs_of_nonpos (by omega)]; ring
    have hS' : ∑ c, (if b c < a c then ((a c:ℤ) - b c) else 0) = ∑ c ∈ S, ((a c:ℤ) - b c) :=
      (Finset.sum_filter _ _).symm
    rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hS']
  have hS : ∑ c ∈ S, ((a c:ℤ) - b c) = (FA.card:ℤ) - FB.card := by
    rw [hFA, hFB, Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_sum]
  have hT : ∑ c, ((b c:ℤ) - a c) = ((Finset.univ.filter (fun v : ↥Yᶜ => (v:V) ∈ B)).card:ℤ) - ((Finset.univ.filter (fun v : ↥Yᶜ => (v:V) ∈ A)).card:ℤ) := by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hsA, hsB]
  have hG : (Gam G X).ncard ≤ {v | v ∈ B ∧ v ∈ Y}.ncard + FB.card := by
    refine (Set.ncard_le_ncard hGam (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans ?_)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  refine ⟨X, hXA, ?_⟩
  have h1 : ((G'.oddComponents).ncard : ℤ) ≤ ((B.ncard:ℤ) - (A.ncard:ℤ)) + 2 * ((FA.card:ℤ) - FB.card) - (({v | v ∈ B ∧ v ∈ Y}.ncard:ℤ) - ({v | v ∈ A ∧ v ∈ Y}.ncard:ℤ)) := by
    have h0 := hodd
    rw [hSum, hS, hT] at h0
    have hA' : ((Finset.univ.filter (fun v : ↥Yᶜ => (v:V) ∈ A)).card : ℤ) + ({v | v ∈ A ∧ v ∈ Y}.ncard : ℤ) = A.ncard := by exact_mod_cast hA
    have hB' : ((Finset.univ.filter (fun v : ↥Yᶜ => (v:V) ∈ B)).card : ℤ) + ({v | v ∈ B ∧ v ∈ Y}.ncard : ℤ) = B.ncard := by exact_mod_cast hB
    linarith
  have hY' : (Y.ncard:ℤ) = ({v | v ∈ A ∧ v ∈ Y}.ncard:ℤ) + ({v | v ∈ B ∧ v ∈ Y}.ncard:ℤ) := by exact_mod_cast hY
  have hG' : ((Gam G X).ncard:ℤ) ≤ ({v | v ∈ B ∧ v ∈ Y}.ncard:ℤ) + FB.card := by exact_mod_cast hG
  have hXc' : (X.ncard:ℤ) = FA.card := by exact_mod_cast hXc
  rw [hXc']
  linarith

lemma down {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Set V)
    (hb : G.IsBipartiteWith A B) (hu : A ∪ B = Set.univ) (X : Set V) (hX : X ⊆ A) :
    ∃ Y : Set V, (B.ncard : ℤ) - (A.ncard : ℤ) + 2 * ((X.ncard : ℤ) - ((Gam G X).ncard : ℤ))
      ≤ (((G.induce Yᶜ).oddComponents).ncard : ℤ) - (Y.ncard : ℤ) := by
  set Y : Set V := Gam G X ∪ (A \ X) with hYdef
  refine ⟨Y, ?_⟩
  have hGB : Gam G X ⊆ B := by
    rintro v ⟨x, hx, hadj⟩
    rcases hb.2 hadj with h | h
    · exact h.2
    · exact absurd (hX hx) (fun h' => Set.disjoint_left.mp hb.1 h' h.1)
  have noadj : ∀ u v : V, u ∉ Y → v ∉ Y → ¬ G.Adj u v := by
    have key : ∀ u v : V, u ∈ A → u ∉ Y → v ∉ Y → ¬ G.Adj u v := by
      intro u v huA hu hv hadj
      have huX : u ∈ X := by
        by_contra h; exact hu (Or.inr ⟨huA, h⟩)
      exact hv (Or.inl ⟨u, huX, hadj⟩)
    intro u v hu hv hadj
    rcases hb.2 hadj with h | h
    · exact key u v h.1 hu hv hadj
    · exact key v u h.2 hv hu hadj.symm
  set G' := G.induce Yᶜ with hG'
  have hreach : ∀ u v : ↥Yᶜ, G'.Reachable u v → u = v := by
    intro u v h
    obtain ⟨p⟩ := h
    cases p with
    | nil => rfl
    | @cons _ w _ h p =>
      exact absurd (show G.Adj (u:V) (w:V) by simpa [hG'] using h) (noadj (u:V) (w:V) u.2 w.2)
  have hinj : Function.Injective G'.connectedComponentMk := by
    intro u v h
    exact hreach u v (SimpleGraph.ConnectedComponent.eq.mp h)
  have hbij : Function.Bijective G'.connectedComponentMk :=
    ⟨hinj, fun c => c.exists_rep⟩
  have hoddall : G'.oddComponents = Set.univ := by
    ext c
    simp only [Set.mem_univ, iff_true, SimpleGraph.oddComponents, Set.mem_setOf_eq]
    obtain ⟨v, rfl⟩ := hbij.2 c
    have : (G'.connectedComponentMk v).supp = {v} := by
      ext w
      simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
      constructor
      · intro h; exact hinj h
      · rintro rfl; rfl
    rw [this, Set.ncard_singleton]; exact odd_one
  have hcard : G'.oddComponents.ncard = Yᶜ.ncard := by
    rw [hoddall, Set.ncard_univ, ← Nat.card_eq_of_bijective _ hbij]
    first
      | exact Nat.card_coe_set_eq _
      | exact Set.Nat.card_coe_set_eq _
      | exact (Set.ncard_def _).symm
      | rfl
  have hYc : Y.ncard + Yᶜ.ncard = Nat.card V := Set.ncard_add_ncard_compl Y
  have hV : A.ncard + B.ncard = Nat.card V := by
    rw [← Set.ncard_union_eq hb.1, hu, Set.ncard_univ]
  have hYn : Y.ncard = (Gam G X).ncard + (A \ X).ncard := by
    have hdj : Disjoint (Gam G X) (A \ X) := by
      rw [Set.disjoint_left]; intro v h h'; exact Set.disjoint_left.mp hb.1 h'.1 (hGB h)
    rw [hYdef]; exact Set.ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _)
  have hAX : (A \ X).ncard + X.ncard = A.ncard := Set.ncard_diff_add_ncard_of_subset hX
  rw [hcard]
  have e1 : ((Y.ncard : ℕ) : ℤ) + (Yᶜ.ncard : ℤ) = (Nat.card V : ℤ) := by exact_mod_cast hYc
  have e2 : (A.ncard : ℤ) + (B.ncard : ℤ) = (Nat.card V : ℤ) := by exact_mod_cast hV
  have e3 : (Y.ncard : ℤ) = ((Gam G X).ncard : ℤ) + ((A \ X).ncard : ℤ) := by exact_mod_cast hYn
  have e4 : ((A \ X).ncard : ℤ) + (X.ncard : ℤ) = A.ncard := by exact_mod_cast hAX
  linarith

end OMA.Sol

theorem OMA.solution : type_of% @OMA.S_mo_112058.main := by
  intro V _ G A B hb hu d d' hd hd'
  haveI := Fintype.ofFinite V
  apply le_antisymm
  · obtain ⟨Y, hY⟩ := hd'.1
    obtain ⟨X, hXA, hle⟩ := OMA.Sol.up G A B hb hu Y
    have := hd.2 (show ((X.ncard : ℤ) - ((Gam G X).ncard : ℤ)) ∈ defVals G A from ⟨X, hXA, rfl⟩)
    linarith
  · obtain ⟨X, hXA, hX⟩ := hd.1
    obtain ⟨Y, hle⟩ := OMA.Sol.down G A B hb hu X hXA
    have := hd'.2 (show ((((G.induce Yᶜ).oddComponents).ncard : ℤ) - (Y.ncard : ℤ)) ∈ defVals' G from ⟨Y, rfl⟩)
    linarith
