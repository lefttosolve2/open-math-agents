import OMAStatements.S_arxiv_2308_01821

namespace Arxiv230801821Proof

open OMA.S_arxiv_2308_01821

private def revArc {n : ℕ} (G H : Digraph n) (u v : Fin n) : Bool :=
  G.arc u v && H.arc v u

private lemma childrenIn_neighbors {n : ℕ} (G : Digraph n) (i : Fin n) :
    childrenIn G i (neighbors G i) = childrenIn G i Finset.univ := by
  unfold childrenIn neighbors
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true, not_or] at hj
  have hfalse : G.arc i j = false := Bool.eq_false_iff.mpr hj.1
  simp [hfalse]

private lemma arc_mem_neighbors_of_not_witness {n : ℕ} {G H : Digraph n}
    (hdeg : ∀ i, childrenIn G i Finset.univ = childrenIn H i Finset.univ)
    (hnw : ¬ witness G H) (i j : Fin n) (harc : H.arc i j = true) :
    G.arc i j = true ∨ G.arc j i = true := by
  have hle : childrenIn G i (neighbors G i) ≤ childrenIn H i (neighbors G i) := by
    by_contra hlt
    exact hnw ⟨i, neighbors G i, Finset.Subset.refl _, fun _ _ u hu _ => hu, Nat.lt_of_not_ge hlt⟩
  rw [childrenIn_neighbors, hdeg i] at hle
  by_contra hnot
  have hj : j ∉ neighbors G i := by
    simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true]
    exact hnot
  have h1 : childrenIn H i (insert j (neighbors G i)) =
      (H.arc i j).toNat + childrenIn H i (neighbors G i) := by
    unfold childrenIn
    exact Finset.sum_insert hj
  have h2 : childrenIn H i (insert j (neighbors G i)) ≤ childrenIn H i Finset.univ := by
    unfold childrenIn
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [harc] at h1
  simp only [Bool.toNat_true] at h1
  omega

private lemma rev_pointwise {n : ℕ} {G H : Digraph n}
    (hGH : ∀ i j, G.arc i j = true → H.arc i j = true ∨ H.arc j i = true)
    (hHG : ∀ i j, H.arc i j = true → G.arc i j = true ∨ G.arc j i = true)
    (i j : Fin n) :
    (G.arc i j).toNat + (revArc G H j i).toNat =
    (H.arc i j).toNat + (revArc G H i j).toNat := by
  unfold revArc
  cases hGij : G.arc i j <;> cases hHij : H.arc i j
  · simp
  · have hGji : G.arc j i = true := (hHG i j hHij).resolve_left (by simp [hGij])
    simp [hGji]
  · have hHji : H.arc j i = true := (hGH i j hGij).resolve_left (by simp [hHij])
    simp [hHji]
  · have hGji : G.arc j i = false := G.asymm i j hGij
    have hHji : H.arc j i = false := H.asymm i j hHij
    simp [hGji, hHji]

private lemma rev_balanced {n : ℕ} {G H : Digraph n}
    (hdeg : ∀ i, childrenIn G i Finset.univ = childrenIn H i Finset.univ)
    (hGH : ∀ i j, G.arc i j = true → H.arc i j = true ∨ H.arc j i = true)
    (hHG : ∀ i j, H.arc i j = true → G.arc i j = true ∨ G.arc j i = true)
    (i : Fin n) :
    ∑ j : Fin n, (revArc G H j i).toNat = ∑ j : Fin n, (revArc G H i j).toNat := by
  have hsum : ∑ j : Fin n, ((G.arc i j).toNat + (revArc G H j i).toNat) =
      ∑ j : Fin n, ((H.arc i j).toNat + (revArc G H i j).toNat) :=
    Finset.sum_congr rfl fun j _ => rev_pointwise hGH hHG i j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hd : ∑ j : Fin n, (G.arc i j).toNat = ∑ j : Fin n, (H.arc i j).toNat := hdeg i
  omega

private lemma reflTransGen_rev_of_balanced {n : ℕ} {R : Fin n → Fin n → Bool}
    (hbal : ∀ i, ∑ j : Fin n, (R j i).toNat = ∑ j : Fin n, (R i j).toNat)
    {u v : Fin n} (huv : R u v = true) :
    Relation.ReflTransGen (fun a b => R a b = true) v u := by
  classical
  let S : Finset (Fin n) :=
    Finset.univ.filter fun x => Relation.ReflTransGen (fun a b => R a b = true) v x
  have hvS : v ∈ S := by
    simp [S, Relation.ReflTransGen.refl]
  have hout : ∑ x ∈ S, ∑ y : Fin n, (R x y).toNat = ∑ x ∈ S, ∑ y ∈ S, (R x y).toNat := by
    refine Finset.sum_congr rfl fun x hx => ?_
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    have hfalse : R x y = false := by
      cases hxy : R x y
      · rfl
      · exfalso
        apply hy
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx.tail hxy
    simp [hfalse]
  have htot : ∑ y : Fin n, ∑ x ∈ S, (R y x).toNat = ∑ x ∈ S, ∑ y ∈ S, (R x y).toNat := by
    rw [Finset.sum_comm]
    calc
      ∑ x ∈ S, ∑ y : Fin n, (R y x).toNat = ∑ x ∈ S, ∑ y : Fin n, (R x y).toNat :=
        Finset.sum_congr rfl fun x _ => hbal x
      _ = ∑ x ∈ S, ∑ y ∈ S, (R x y).toNat := hout
  by_contra hu
  have huS : u ∉ S := by
    simp [S, hu]
  have h1 : ∑ y ∈ insert u S, ∑ x ∈ S, (R y x).toNat =
      (∑ x ∈ S, (R u x).toNat) + ∑ y ∈ S, ∑ x ∈ S, (R y x).toNat :=
    Finset.sum_insert huS
  have h2 : ∑ y ∈ insert u S, ∑ x ∈ S, (R y x).toNat ≤
      ∑ y : Fin n, ∑ x ∈ S, (R y x).toNat :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h3 : (R u v).toNat ≤ ∑ x ∈ S, (R u x).toNat :=
    Finset.single_le_sum (f := fun x => (R u x).toNat) (fun _ _ => Nat.zero_le _) hvS
  rw [huv] at h3
  simp only [Bool.toNat_true] at h3
  omega

private lemma reach_H_of_rev_path {n : ℕ} {G H : Digraph n} {v u : Fin n}
    (h : Relation.ReflTransGen (fun a b => revArc G H a b = true) v u) :
    Relation.ReflTransGen (fun a b => H.arc a b = true) u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    have hHcb : H.arc _ _ = true := ((Bool.and_eq_true _ _).mp hbc).2
    exact Relation.ReflTransGen.head hHcb ih

lemma reach_of_not_witness {n : ℕ} {G H : Digraph n}
    (hdeg : ∀ i, childrenIn G i Finset.univ = childrenIn H i Finset.univ)
    (hnwGH : ¬ witness G H) (hnwHG : ¬ witness H G) {i j : Fin n}
    (h : Relation.ReflTransGen (fun a b => G.arc a b = true) i j) :
    Relation.ReflTransGen (fun a b => H.arc a b = true) i j := by
  have hGH : ∀ a b, G.arc a b = true → H.arc a b = true ∨ H.arc b a = true :=
    arc_mem_neighbors_of_not_witness (fun k => (hdeg k).symm) hnwHG
  have hHG : ∀ a b, H.arc a b = true → G.arc a b = true ∨ G.arc b a = true :=
    arc_mem_neighbors_of_not_witness hdeg hnwGH
  have hbal : ∀ k, ∑ l : Fin n, (revArc G H l k).toNat = ∑ l : Fin n, (revArc G H k l).toNat :=
    rev_balanced hdeg hGH hHG
  have hstep : ∀ a b, G.arc a b = true →
      Relation.ReflTransGen (fun x y => H.arc x y = true) a b := by
    intro a b hab
    rcases hGH a b hab with h1 | h2
    · exact Relation.ReflTransGen.single h1
    · have hrev : revArc G H a b = true := by simp [revArc, hab, h2]
      exact reach_H_of_rev_path (reflTransGen_rev_of_balanced hbal hrev)
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.trans (hstep _ _ hbc)

end Arxiv230801821Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_01821.main := by
  intro n G H _ _ hdeg hneq
  by_contra h
  obtain ⟨hnwGH, hnwHG⟩ := not_or.mp h
  apply hneq
  intro i j
  constructor
  · rintro ⟨hij, hji⟩
    exact ⟨Arxiv230801821Proof.reach_of_not_witness hdeg hnwGH hnwHG hij,
      Arxiv230801821Proof.reach_of_not_witness hdeg hnwGH hnwHG hji⟩
  · rintro ⟨hij, hji⟩
    have hdeg' : ∀ k, OMA.S_arxiv_2308_01821.childrenIn H k Finset.univ =
        OMA.S_arxiv_2308_01821.childrenIn G k Finset.univ := fun k => (hdeg k).symm
    exact ⟨Arxiv230801821Proof.reach_of_not_witness hdeg' hnwHG hnwGH hij,
      Arxiv230801821Proof.reach_of_not_witness hdeg' hnwHG hnwGH hji⟩
