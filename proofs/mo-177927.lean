import OMAStatements.S_mo_177927
import Mathlib

namespace OMA.P177927

open OMA.S_mo_177927

theorem adj_ll {n : ℕ} (i j : Fin n) :
    ¬ (subdivision n).Adj (Sum.inl i) (Sum.inl j) := fun h => h

theorem adj_rr {n : ℕ} (e e' : Edge n) :
    ¬ (subdivision n).Adj (Sum.inr e) (Sum.inr e') := fun h => h

theorem adj_lr {n : ℕ} (i : Fin n) (e : Edge n) :
    (subdivision n).Adj (Sum.inl i) (Sum.inr e) ↔ i ∈ e.val := Iff.rfl

theorem adj_rl {n : ℕ} (i : Fin n) (e : Edge n) :
    (subdivision n).Adj (Sum.inr e) (Sum.inl i) ↔ i ∈ e.val := Iff.rfl

theorem adj_inl_right {n : ℕ} {x : Vertex n} {j : Fin n}
    (h : (subdivision n).Adj x (Sum.inl j)) : ∃ e : Edge n, x = Sum.inr e ∧ j ∈ e.val := by
  cases x with
  | inl i => exact absurd h (adj_ll i j)
  | inr e => exact ⟨e, rfl, h⟩

theorem adj_inr_right {n : ℕ} {x : Vertex n} {e : Edge n}
    (h : (subdivision n).Adj x (Sum.inr e)) : ∃ i : Fin n, x = Sum.inl i ∧ i ∈ e.val := by
  cases x with
  | inl i => exact ⟨i, rfl, h⟩
  | inr e' => exact absurd h (adj_rr e' e)

def pair {n : ℕ} (a b : Fin n) (h : a ≠ b) : Edge n := ⟨{a, b}, Finset.card_pair h⟩

theorem left_mem_pair {n : ℕ} (a b : Fin n) (h : a ≠ b) : a ∈ (pair a b h).val := by
  show a ∈ ({a, b} : Finset (Fin n))
  simp

theorem right_mem_pair {n : ℕ} (a b : Fin n) (h : a ≠ b) : b ∈ (pair a b h).val := by
  show b ∈ ({a, b} : Finset (Fin n))
  simp

-- If one original vertex goes to an original vertex, all of them do.
theorem inl_propagate {n : ℕ} {g : Equiv.Perm (Vertex n)} (hg : g ∈ automorphisms n)
    {i j : Fin n} (h : g (Sum.inl i) = Sum.inl j) (i' : Fin n) :
    ∃ j', g (Sum.inl i') = Sum.inl j' := by
  by_cases hii : i' = i
  · subst hii; exact ⟨j, h⟩
  · have h1 : (subdivision n).Adj (g (Sum.inr (pair i' i hii))) (g (Sum.inl i)) :=
      (hg _ _).mpr ((adj_rl _ _).mpr (right_mem_pair i' i hii))
    rw [h] at h1
    obtain ⟨e', he', -⟩ := adj_inl_right h1
    have h2 : (subdivision n).Adj (g (Sum.inl i')) (g (Sum.inr (pair i' i hii))) :=
      (hg _ _).mpr ((adj_lr _ _).mpr (left_mem_pair i' i hii))
    rw [he'] at h2
    obtain ⟨j', hj', -⟩ := adj_inr_right h2
    exact ⟨j', hj'⟩

theorem inr_of_inl {n : ℕ} {g : Equiv.Perm (Vertex n)} (hg : g ∈ automorphisms n)
    (hl : ∀ i, ∃ j, g (Sum.inl i) = Sum.inl j) (e : Edge n) :
    ∃ e', g (Sum.inr e) = Sum.inr e' := by
  obtain ⟨a, ha⟩ : e.val.Nonempty := Finset.card_pos.mp (by rw [e.prop]; norm_num)
  obtain ⟨j, hj⟩ := hl a
  have h1 : (subdivision n).Adj (g (Sum.inr e)) (g (Sum.inl a)) :=
    (hg _ _).mpr ((adj_rl _ _).mpr ha)
  rw [hj] at h1
  obtain ⟨e', he', -⟩ := adj_inl_right h1
  exact ⟨e', he'⟩

theorem inl_of_inr {n : ℕ} {g : Equiv.Perm (Vertex n)} (hg : g ∈ automorphisms n)
    (hl : ∀ i, ∃ e', g (Sum.inl i) = Sum.inr e') (e : Edge n) :
    ∃ j, g (Sum.inr e) = Sum.inl j := by
  obtain ⟨a, ha⟩ : e.val.Nonempty := Finset.card_pos.mp (by rw [e.prop]; norm_num)
  obtain ⟨e', he'⟩ := hl a
  have h1 : (subdivision n).Adj (g (Sum.inr e)) (g (Sum.inl a)) :=
    (hg _ _).mpr ((adj_rl _ _).mpr ha)
  rw [he'] at h1
  obtain ⟨j, hj, -⟩ := adj_inr_right h1
  exact ⟨j, hj⟩

-- If one original vertex goes to an edge vertex, all of them do.
theorem all_swap {n : ℕ} {g : Equiv.Perm (Vertex n)} (hg : g ∈ automorphisms n)
    {i : Fin n} (hi : ∀ j, g (Sum.inl i) ≠ Sum.inl j) (i' : Fin n) :
    ∃ e, g (Sum.inl i') = Sum.inr e := by
  rcases hgi' : g (Sum.inl i') with j' | e'
  · obtain ⟨j, hj⟩ := inl_propagate hg hgi' i
    exact absurd hj (hi j)
  · exact ⟨e', rfl⟩

theorem lift_inl {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    lift p (Sum.inl i) = Sum.inl (p i) := rfl

theorem lift_inr {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Edge n) :
    lift p (Sum.inr e) = Sum.inr (edgePerm p e) := rfl

theorem edgePerm_val {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Edge n) :
    (edgePerm p e).val = e.val.map p.toEmbedding := rfl

theorem lift_mem {n : ℕ} (p : Equiv.Perm (Fin n)) : lift p ∈ automorphisms n := by
  intro x y
  cases x with
  | inl i =>
    cases y with
    | inl j => exact ⟨fun h => absurd h (adj_ll _ _), fun h => absurd h (adj_ll _ _)⟩
    | inr e =>
      rw [lift_inl, lift_inr, adj_lr, adj_lr, edgePerm_val]
      simp
  | inr e =>
    cases y with
    | inl j =>
      rw [lift_inl, lift_inr, adj_rl, adj_rl, edgePerm_val]
      simp
    | inr e' => exact ⟨fun h => absurd h (adj_rr _ _), fun h => absurd h (adj_rr _ _)⟩

theorem lift_one {n : ℕ} : lift (1 : Equiv.Perm (Fin n)) = 1 := by
  apply Equiv.ext
  intro x
  cases x with
  | inl i => rfl
  | inr e =>
    rw [lift_inr]
    show Sum.inr (edgePerm 1 e) = Sum.inr e
    congr 1
    apply Subtype.ext
    rw [edgePerm_val]
    ext a
    rw [Finset.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hb
    · intro h
      exact ⟨a, h, rfl⟩

theorem lift_mul {n : ℕ} (p q : Equiv.Perm (Fin n)) : lift (p * q) = lift p * lift q := by
  apply Equiv.ext
  intro x
  cases x with
  | inl i => rfl
  | inr e =>
    show Sum.inr (edgePerm (p * q) e) = Sum.inr (edgePerm p (edgePerm q e))
    congr 1
    apply Subtype.ext
    rw [edgePerm_val, edgePerm_val, edgePerm_val]
    ext a
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨q b, ⟨b, hb, rfl⟩, rfl⟩
    · rintro ⟨c, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨b, hb, rfl⟩

theorem lift_inj {n : ℕ} : Function.Injective (lift : Equiv.Perm (Fin n) → Equiv.Perm (Vertex n)) := by
  intro p q h
  apply Equiv.ext
  intro i
  have h1 : lift p (Sum.inl i) = lift q (Sum.inl i) := by rw [h]
  rw [lift_inl, lift_inl] at h1
  exact Sum.inl_injective h1

theorem lift_mem_closure {n : ℕ} (p : Equiv.Perm (Fin n)) :
    lift p ∈ Subgroup.closure (swaps n) := by
  induction p using Equiv.Perm.swap_induction_on with
  | one => rw [lift_one]; exact one_mem _
  | swap_mul f x y hxy ih =>
    rw [lift_mul]
    exact mul_mem (Subgroup.subset_closure ⟨(x, y), rfl⟩) ih

-- A type-preserving automorphism is induced by a permutation.
theorem type_pres {n : ℕ} {g : Equiv.Perm (Vertex n)} (hg : g ∈ automorphisms n)
    (hl : ∀ i, ∃ j, g (Sum.inl i) = Sum.inl j) : ∃ p : Equiv.Perm (Fin n), g = lift p := by
  have hr := inr_of_inl hg hl
  choose p hp using hl
  have hinj : Function.Injective p := by
    intro a b hab
    have h1 : g (Sum.inl a) = g (Sum.inl b) := by rw [hp, hp, hab]
    exact Sum.inl_injective (g.injective h1)
  have hbij : Function.Bijective p := Finite.injective_iff_bijective.mp hinj
  refine ⟨Equiv.ofBijective p hbij, ?_⟩
  apply Equiv.ext
  intro x
  cases x with
  | inl i => rw [hp]; rfl
  | inr e =>
    obtain ⟨e', he'⟩ := hr e
    rw [he', lift_inr]
    congr 1
    apply Subtype.ext
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [edgePerm_val, Finset.mem_map] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      have h1 : (subdivision n).Adj (g (Sum.inl a)) (g (Sum.inr e)) :=
        (hg _ _).mpr ((adj_lr _ _).mpr ha)
      rw [hp, he'] at h1
      exact h1
    · rw [e'.prop, (edgePerm _ e).prop]

theorem choose_two_eq {n : ℕ} (h : n = n.choose 2) : n = 0 ∨ n = 3 := by
  rcases n with _ | _ | _ | _ | m
  · left; rfl
  · simp at h
  · simp at h
  · right; rfl
  · exfalso
    have h1 : (m + 4).choose 2 = (m + 3).choose 1 + (m + 3).choose 2 := Nat.choose_succ_succ _ _
    have h2 : (m + 3).choose 2 = (m + 2).choose 1 + (m + 2).choose 2 := Nat.choose_succ_succ _ _
    rw [Nat.choose_one_right] at h1 h2
    have h' : m + 4 = (m + 4).choose 2 := h
    omega

-- If some original vertex is sent to an edge vertex then `n = 3`.
theorem swap_imp_three {n : ℕ} {g : Equiv.Perm (Vertex n)} (hg : g ∈ automorphisms n)
    {i : Fin n} (hi : ∀ j, g (Sum.inl i) ≠ Sum.inl j) : n = 3 := by
  have hall := all_swap hg hi
  have hall2 := inl_of_inr hg hall
  choose φ hφ using hall
  choose ψ hψ using hall2
  have hφi : Function.Injective φ := by
    intro a b hab
    have h1 : g (Sum.inl a) = g (Sum.inl b) := by rw [hφ, hφ, hab]
    exact Sum.inl_injective (g.injective h1)
  have hψi : Function.Injective ψ := by
    intro a b hab
    have h1 : g (Sum.inr a) = g (Sum.inr b) := by rw [hψ, hψ, hab]
    exact Sum.inr_injective (g.injective h1)
  have hc : Fintype.card (Fin n) = Fintype.card (Edge n) :=
    le_antisymm (Fintype.card_le_of_injective φ hφi) (Fintype.card_le_of_injective ψ hψi)
  have hc2 : Fintype.card (Edge n) = n.choose 2 := by
    have := Fintype.card_finset_len (α := Fin n) 2
    rw [Fintype.card_fin] at this
    exact this
  rw [Fintype.card_fin, hc2] at hc
  rcases choose_two_eq hc with h0 | h3
  · subst h0; exact i.elim0
  · exact h3

theorem type_pres_of_ne {n : ℕ} (hn : n ≠ 3) {g : Equiv.Perm (Vertex n)}
    (hg : g ∈ automorphisms n) : ∃ p : Equiv.Perm (Fin n), g = lift p := by
  apply type_pres hg
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi⟩ := hcon
  exact hn (swap_imp_three hg hi)

theorem aut_eq_range {n : ℕ} (hn : n ≠ 3) :
    (automorphisms n : Set (Equiv.Perm (Vertex n))) = Set.range lift := by
  ext g
  constructor
  · intro hg
    obtain ⟨p, hp⟩ := type_pres_of_ne hn hg
    exact ⟨p, hp.symm⟩
  · rintro ⟨p, rfl⟩
    exact lift_mem p

theorem card_aut {n : ℕ} (hn : n ≠ 3) : Nat.card (automorphisms n) = n.factorial := by
  have h1 : Nat.card (automorphisms n) =
      (automorphisms n : Set (Equiv.Perm (Vertex n))).ncard := Nat.card_coe_set_eq _
  rw [h1, aut_eq_range hn, Set.ncard_range_of_injective lift_inj, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

-- The hexagon.

theorem card_erase3 (i : Fin 3) : (Finset.univ.erase i : Finset (Fin 3)).card = 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

def eps (i : Fin 3) : Edge 3 := ⟨Finset.univ.erase i, card_erase3 i⟩

theorem mem_eps (i k : Fin 3) : i ∈ (eps k).val ↔ i ≠ k := by
  show i ∈ (Finset.univ.erase k : Finset (Fin 3)) ↔ i ≠ k
  simp

theorem eps_inj : Function.Injective eps := by
  intro i j h
  by_contra hne
  have h1 : i ∈ (eps j).val := (mem_eps i j).mpr hne
  rw [← h] at h1
  exact (mem_eps i i).mp h1 rfl

theorem eps_bij : Function.Bijective eps := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨eps_inj, ?_⟩
  have := Fintype.card_finset_len (α := Fin 3) 2
  rw [Fintype.card_fin] at this
  rw [Fintype.card_fin]
  exact this.symm

noncomputable def epsE : Fin 3 ≃ Edge 3 := Equiv.ofBijective eps eps_bij

noncomputable def f3 : Equiv.Perm (Vertex 3) :=
  (Equiv.sumCongr epsE epsE.symm).trans (Equiv.sumComm _ _)

theorem f3_inl (i : Fin 3) : f3 (Sum.inl i) = Sum.inr (eps i) := rfl

theorem f3_inr (e : Edge 3) : f3 (Sum.inr e) = Sum.inl (epsE.symm e) := rfl

theorem f3_inr_eps (i : Fin 3) : f3 (Sum.inr (eps i)) = Sum.inl i := by
  rw [f3_inr]
  congr 1
  exact epsE.symm_apply_apply i

theorem f3_mul : f3 * f3 = 1 := by
  apply Equiv.ext
  intro x
  cases x with
  | inl i =>
    show f3 (f3 (Sum.inl i)) = Sum.inl i
    rw [f3_inl, f3_inr_eps]
  | inr e =>
    obtain ⟨k, rfl⟩ := eps_bij.2 e
    show f3 (f3 (Sum.inr (eps k))) = Sum.inr (eps k)
    rw [f3_inr_eps, f3_inl]

theorem f3_mem : f3 ∈ automorphisms 3 := by
  intro x y
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      rw [f3_inl, f3_inl]
      exact ⟨fun h => absurd h (adj_rr _ _), fun h => absurd h (adj_ll _ _)⟩
    | inr e =>
      obtain ⟨k, rfl⟩ := eps_bij.2 e
      rw [f3_inl, f3_inr_eps, adj_rl, adj_lr, mem_eps, mem_eps]
      exact ne_comm
  | inr e =>
    obtain ⟨k, rfl⟩ := eps_bij.2 e
    cases y with
    | inl j =>
      rw [f3_inl, f3_inr_eps, adj_rl, adj_lr, mem_eps, mem_eps]
      exact ne_comm
    | inr e' =>
      obtain ⟨k', rfl⟩ := eps_bij.2 e'
      rw [f3_inr_eps, f3_inr_eps]
      exact ⟨fun h => absurd h (adj_ll _ _), fun h => absurd h (adj_rr _ _)⟩

theorem aut3_cases {g : Equiv.Perm (Vertex 3)} (hg : g ∈ automorphisms 3) :
    (∃ p : Equiv.Perm (Fin 3), g = lift p) ∨ (∃ p : Equiv.Perm (Fin 3), g = lift p * f3) := by
  by_cases h : ∀ i, ∃ j, g (Sum.inl i) = Sum.inl j
  · left; exact type_pres hg h
  · right
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hall := all_swap hg hi
    have hall2 := inl_of_inr hg hall
    have hgf : g * f3 ∈ automorphisms 3 := mul_mem hg f3_mem
    have h3 : ∀ i, ∃ j, (g * f3) (Sum.inl i) = Sum.inl j := fun i => hall2 (eps i)
    obtain ⟨p, hp⟩ := type_pres hgf h3
    refine ⟨p, ?_⟩
    rw [← hp, mul_assoc, f3_mul, mul_one]

theorem aut3_eq :
    (automorphisms 3 : Set (Equiv.Perm (Vertex 3))) =
      Set.range lift ∪ Set.range (fun p : Equiv.Perm (Fin 3) => lift p * f3) := by
  ext g
  constructor
  · intro hg
    rcases aut3_cases hg with ⟨p, hp⟩ | ⟨p, hp⟩
    · exact Or.inl ⟨p, hp.symm⟩
    · exact Or.inr ⟨p, hp.symm⟩
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact lift_mem p
    · exact mul_mem (lift_mem p) f3_mem

theorem card_aut3 : Nat.card (automorphisms 3) = 12 := by
  have h1 : Nat.card (automorphisms 3) =
      (automorphisms 3 : Set (Equiv.Perm (Vertex 3))).ncard := Nat.card_coe_set_eq _
  have hdisj : Disjoint (Set.range (lift : Equiv.Perm (Fin 3) → Equiv.Perm (Vertex 3)))
      (Set.range (fun p : Equiv.Perm (Fin 3) => lift p * f3)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have hq' : lift q * f3 = lift p := hq
    have h2 : (lift q * f3) (Sum.inl 0) = lift p (Sum.inl 0) := by rw [hq']
    have h3 : (lift q * f3) (Sum.inl 0) = Sum.inr (edgePerm q (eps 0)) := rfl
    rw [h3, lift_inl] at h2
    exact Sum.inr_ne_inl h2
  have hinj : Function.Injective (fun p : Equiv.Perm (Fin 3) => lift p * f3) := by
    intro p q h
    exact lift_inj (mul_right_cancel h)
  rw [h1, aut3_eq, Set.ncard_union_eq hdisj, Set.ncard_range_of_injective lift_inj,
    Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]
  rfl

end OMA.P177927

open OMA.S_mo_177927 OMA.P177927

theorem OMA.solution : type_of% @OMA.S_mo_177927.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    apply le_antisymm
    · intro g hg
      obtain ⟨p, rfl⟩ := type_pres_of_ne hn hg
      exact lift_mem_closure p
    · rw [Subgroup.closure_le]
      rintro _ ⟨⟨a, b⟩, rfl⟩
      exact lift_mem _
  · refine ⟨f3, fun i => ⟨card_erase3 i, rfl⟩, f3_mul, ?_⟩
    apply le_antisymm
    · intro g hg
      rcases aut3_cases hg with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact Subgroup.closure_mono (Set.subset_insert _ _) (lift_mem_closure p)
      · exact mul_mem (Subgroup.closure_mono (Set.subset_insert _ _) (lift_mem_closure p))
          (Subgroup.subset_closure (Set.mem_insert _ _))
    · rw [Subgroup.closure_le]
      intro x hx
      rcases hx with rfl | ⟨⟨a, b⟩, rfl⟩
      · exact f3_mem
      · exact lift_mem _
  · intro n
    split_ifs with h
    · subst h; exact card_aut3
    · exact card_aut h
