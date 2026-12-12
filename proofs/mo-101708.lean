-- Streamlined ZFC diagonal disproof of mo-101708, retaining the construction of the incumbent.
import OMAStatements.S_mo_101708

namespace OMA.P_mo_101708

open OMA.S_mo_101708 Cardinal Set

abbrev X := ℕ → ℕ
abbrev Idx := Bool × (List ℕ → ℕ)

def phi (i : Idx) : X → X := if i.1 then playI i.2 else playII i.2

theorem exists_fresh (T : Set X) (hT : #T < #X) (c : ℕ) : ∃ p : X, p ∉ T ∧ p 0 ≠ c := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  let emb : X → X := fun x n => Nat.casesOn n (c + 1) x
  have hinj : Function.Injective emb := fun x y hxy => funext fun n => congrFun hxy (n + 1)
  have hsub : range emb ⊆ T := by rintro _ ⟨x, rfl⟩; by_contra hx; simpa [emb] using hcon (emb x) hx
  exact absurd hT (not_lt.mpr (by simpa [mk_range_eq emb hinj] using mk_le_mk_of_subset hsub))

variable (r : Idx → Idx → Prop) [IsWellOrder Idx r]

open Classical in
noncomputable def P : Idx → X :=
  (IsWellFounded.wf : WellFounded r).fix fun i prev =>
    if h : ∃ p : X, (∀ j (hj : r j i), p ≠ prev j hj ∧ p ≠ phi j (prev j hj)) ∧ p 0 ≠ i.2 []
    then Classical.choose h else fun _ => 0

theorem P_spec (hr : ord #Idx = Ordinal.type r) (i : Idx) :
    (∀ j, r j i → P r i ≠ P r j ∧ P r i ≠ phi j (P r j)) ∧ P r i 0 ≠ i.2 [] := by
  classical
  have hcard : #Idx = #X := by
    have h1 : #(List ℕ → ℕ) = #X :=
      Cardinal.mk_congr (Equiv.arrowCongr (Denumerable.eqv (List ℕ)) (Equiv.refl ℕ))
    rw [show #Idx = #Bool * #(List ℕ → ℕ) by simp, h1, mk_bool]
    exact Cardinal.mul_eq_right (aleph0_le_mk X) (le_trans (natCast_lt_aleph0 (n := 2)).le (aleph0_le_mk X)) two_ne_zero
  have hex : ∃ p : X, (∀ j, r j i → p ≠ P r j ∧ p ≠ phi j (P r j)) ∧ p 0 ≠ i.2 [] := by
    let T : Set X := range (fun j : {j // r j i} => P r j) ∪ range (fun j : {j // r j i} => phi j (P r j))
    have hlt : #{j // r j i} < #X := by
      have := Cardinal.card_typein_lt (r := r) i hr
      rwa [Ordinal.card_typein, hcard] at this
    have hT : #T < #X := (mk_union_le _ _).trans_lt <|
      Cardinal.add_lt_of_lt (aleph0_le_mk X) (mk_range_le.trans_lt hlt) (mk_range_le.trans_lt hlt)
    obtain ⟨p, hp, hp0⟩ := exists_fresh T hT (i.2 [])
    exact ⟨p, fun j hj => ⟨fun h => hp (Or.inl ⟨⟨j, hj⟩, h.symm⟩), fun h => hp (Or.inr ⟨⟨j, hj⟩, h.symm⟩)⟩, hp0⟩
  have hPe : P r i = if h : ∃ p : X, (∀ j, r j i → p ≠ P r j ∧ p ≠ phi j (P r j)) ∧ p 0 ≠ i.2 []
      then Classical.choose h else fun _ => 0 := by unfold P; rw [WellFounded.fix_eq]
  rw [hPe, dif_pos hex]
  exact Classical.choose_spec hex

noncomputable def L : Idx → Prop :=
  (IsWellFounded.wf : WellFounded r).fix fun i prev =>
    ((∃ j, ∃ _ : r j i, P r j = phi i (P r i) ∧ prev j ‹_›) ↔ i.1 = false)

theorem L_eq (i : Idx) : L r i ↔ ((∃ j, r j i ∧ P r j = phi i (P r i) ∧ L r j) ↔ i.1 = false) := by
  have h : L r i = ((∃ j, ∃ _ : r j i, P r j = phi i (P r i) ∧ L r j) ↔ i.1 = false) := by
    unfold L; rw [WellFounded.fix_eq]
  rw [h]; simp only [exists_prop]

def A : Set X := {x | ∃ i, P r i = x ∧ L r i}

theorem mem_A (hr : ord #Idx = Ordinal.type r) (i : Idx) : P r i ∈ A r ↔ L r i :=
  ⟨fun ⟨j, hj, hL⟩ => by
    rcases trichotomous_of r i j with h1 | h1 | h1
    · exact absurd hj ((P_spec r hr j).1 i h1).1
    · rwa [← h1] at hL
    · exact absurd hj.symm ((P_spec r hr i).1 j h1).1, fun h => ⟨i, rfl, h⟩⟩

theorem img_mem_A (hr : ord #Idx = Ordinal.type r) (i : Idx) (hne : phi i (P r i) ≠ P r i) :
    phi i (P r i) ∈ A r ↔ ∃ j, r j i ∧ P r j = phi i (P r i) ∧ L r j :=
  ⟨fun ⟨j, hj, hL⟩ => ⟨j, by
    rcases trichotomous_of r j i with h1 | h1 | h1
    · exact h1
    · subst h1; exact absurd hj.symm hne
    · exact absurd hj ((P_spec r hr j).1 i h1).2, hj, hL⟩, fun ⟨j, _, hj, hL⟩ => ⟨j, hj, hL⟩⟩

theorem keyI (hr : ord #Idx = Ordinal.type r) (s : List ℕ → ℕ) :
    ∃ g : X, (playI s g ∈ A r ↔ g ∉ A r) := by
  refine ⟨P r (true, s), ?_⟩
  have h1 := img_mem_A r hr (true, s) (fun h => (P_spec r hr (true, s)).2 (congrFun h 0).symm)
  have h2 := mem_A r hr (true, s)
  have h3 := L_eq r (true, s)
  simp only [phi, if_true, Bool.true_eq_false, iff_false] at h1 h3
  rw [h1, h2, h3, not_not]

theorem keyII (hr : ord #Idx = Ordinal.type r) (s : List ℕ → ℕ) :
    ∃ f : X, (f ∈ A r ↔ playII s f ∈ A r) := by
  refine ⟨P r (false, s), ?_⟩
  by_cases hne : phi (false, s) (P r (false, s)) = P r (false, s)
  · simp only [phi, Bool.false_eq_true, if_false] at hne; rw [hne]
  · have h1 := img_mem_A r hr (false, s) hne
    have h2 := mem_A r hr (false, s)
    have h3 := L_eq r (false, s)
    simp only [phi, Bool.false_eq_true, if_false, iff_true] at h1 h3
    rw [h1, h2, h3]

end OMA.P_mo_101708

open OMA.S_mo_101708 OMA.P_mo_101708 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101708.main) := by
  intro h
  obtain ⟨r, wo, hr⟩ := Cardinal.exists_ord_eq Idx
  have hdet : WadgeDet {A r} {A r} := fun C hC B hB => by
    rw [Set.mem_singleton_iff.mp hC, Set.mem_singleton_iff.mp hB]
    exact Or.inr ⟨fun l => l.getLastD 0, fun f => by
      rw [show playII (fun l => l.getLastD 0) f = f by funext n; simp [playII, List.range_succ]]⟩
  have ref (B C : Set X) (hBC : B = A r ∧ C = (A r)ᶜ ∨ B = (A r)ᶜ ∧ C = A r) : ¬ Determined B C := by
    rintro (⟨s, hs⟩ | ⟨s, hs⟩)
    · obtain ⟨g, hg⟩ := keyI r hr s
      have := hs g
      rcases hBC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Set.mem_compl_iff] at this <;> tauto
    · obtain ⟨f, hf⟩ := keyII r hr s
      have := hs f
      rcases hBC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Set.mem_compl_iff] at this <;> tauto
  rcases h {A r} {A r} hdet with h1 | h1
  · exact ref (A r) (A r)ᶜ (Or.inl ⟨rfl, rfl⟩) (h1 (A r) rfl (A r)ᶜ ⟨A r, rfl, rfl⟩)
  · exact ref (A r)ᶜ (A r) (Or.inr ⟨rfl, rfl⟩) (h1 (A r)ᶜ ⟨A r, rfl, rfl⟩ (A r) rfl)
