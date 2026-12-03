import OMAStatements.S_mo_427492

namespace OMA.P_mo_427492

open OMA.S_mo_427492

open Classical in
private lemma shortest_spec {d : ℕ} (w : Lattice d → ℕ) (x : Lattice d) :
    Attains w x (shortest w x) := by
  unfold shortest
  exact Nat.find_spec (exists_cost w x)

open Classical in
private lemma shortest_le_of_attains {d : ℕ} {w : Lattice d → ℕ} {x : Lattice d} {n : ℕ}
    (h : Attains w x n) : shortest w x ≤ n := by
  unfold shortest
  exact Nat.find_min' (exists_cost w x) h

private lemma shortest_le_weight {d : ℕ} (w : Lattice d → ℕ) (x : Lattice d) :
    shortest w x ≤ w x :=
  shortest_le_of_attains (exists_cost w x).choose_spec |> fun _ =>
    shortest_le_of_attains ⟨[x], by simp, by simp [Cost]⟩

private lemma isLength_shortest {d : ℕ} (w : Lattice d → ℕ) (hw : ∀ x, w (-x) = w x) :
    IsLength (shortest w) := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : Attains w 0 0 := ⟨[], by simp, by simp [Cost]⟩
    exact Nat.eq_zero_of_le_zero (shortest_le_of_attains h0)
  · intro x
    have hle : ∀ y : Lattice d, shortest w (-y) ≤ shortest w y := by
      intro y
      obtain ⟨v, hv_sum, hv_cost⟩ := shortest_spec w y
      refine shortest_le_of_attains ⟨v.map (-·), ?_, ?_⟩
      · have hneg : (v.map (-·)).sum = -v.sum := by
          clear hv_sum hv_cost
          induction v with
          | nil => simp
          | cons a l ih => simp [ih]; abel
        rw [hneg, hv_sum]
      · unfold Cost at hv_cost ⊢
        rw [List.map_map]
        have hfun : (w ∘ fun a => -a) = w := funext hw
        rw [hfun]
        exact hv_cost
    exact le_antisymm (hle x) (by simpa using hle (-x))
  · intro x y
    obtain ⟨v₁, hv₁_sum, hv₁_cost⟩ := shortest_spec w x
    obtain ⟨v₂, hv₂_sum, hv₂_cost⟩ := shortest_spec w y
    refine shortest_le_of_attains ⟨v₁ ++ v₂, ?_, ?_⟩
    · rw [List.sum_append, hv₁_sum, hv₂_sum]
    · unfold Cost at hv₁_cost hv₂_cost ⊢
      rw [List.map_append, List.sum_append, hv₁_cost, hv₂_cost]

private lemma shortest_eq_self_of_isLength {d : ℕ} {ℓ : Lattice d → ℕ} (hℓ : IsLength ℓ) :
    ℓ = shortest ℓ := by
  funext x
  have hle_cost : ∀ v : List (Lattice d), ℓ v.sum ≤ Cost ℓ v := by
    intro v
    induction v with
    | nil => simp [Cost, hℓ.1]
    | cons a l ih =>
      simp only [List.sum_cons, Cost, List.map_cons]
      exact le_trans (hℓ.2.2 a l.sum) (Nat.add_le_add_left ih (ℓ a))
  obtain ⟨v, hv_sum, hv_cost⟩ := shortest_spec ℓ x
  have h1 : ℓ x ≤ shortest ℓ x := by
    rw [← hv_cost, ← hv_sum]
    exact hle_cost v
  exact le_antisymm h1 (shortest_le_weight ℓ x)

private lemma filter_nonzero_sum {d : ℕ} (v : List (Lattice d)) :
    (v.filter (fun a => decide (a ≠ 0))).sum = v.sum := by
  induction v with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a = 0
    · subst ha; simp at ih ⊢; exact ih
    · simp [ha] at ih ⊢; exact ih

private lemma filter_nonzero_cost_le {d : ℕ} (w : Lattice d → ℕ) (v : List (Lattice d)) :
    Cost w (v.filter (fun a => decide (a ≠ 0))) ≤ Cost w v := by
  induction v with
  | nil => simp [Cost]
  | cons a l ih =>
    unfold Cost at ih ⊢
    by_cases ha : a = 0
    · simp [ha] at ih ⊢; omega
    · simp [ha] at ih ⊢; omega

theorem solution : type_of% @OMA.S_mo_427492.main := by
  intro d
  constructor
  · intro ℓ
    constructor
    · intro hℓ
      exact ⟨ℓ, hℓ.2.1, shortest_eq_self_of_isLength hℓ⟩
    · rintro ⟨w, hw, rfl⟩
      exact isLength_shortest w hw
  · intro w hw
    constructor
    · intro hprop
      constructor
      · intro x hx
        by_contra h0
        have hwx : w x = 0 := Nat.eq_zero_of_not_pos h0
        have hfin : {y : Lattice d | shortest w y = 0}.Finite := hprop 0
        have hsub : Set.range (fun k : ℕ => (k : ℤ) • x) ⊆ {y : Lattice d | shortest w y = 0} := by
          rintro _ ⟨k, rfl⟩
          change shortest w ((k : ℤ) • x) = 0
          have hatt : Attains w ((k : ℤ) • x) 0 := by
            refine ⟨List.replicate k x, ?_, ?_⟩
            · rw [List.sum_replicate, natCast_zsmul]
            · simp [Cost, hwx]
          exact Nat.eq_zero_of_le_zero (shortest_le_of_attains hatt)
        have hinj : Function.Injective (fun k : ℕ => (k : ℤ) • x) := by
          intro k₁ k₂ heq
          dsimp only at heq
          have hsub0 : ((k₁ : ℤ) - (k₂ : ℤ)) • x = 0 := by
            rw [sub_smul, heq, sub_self]
          have hne_i : ∃ i : Fin d, x i ≠ 0 := by
            by_contra hall
            push_neg at hall
            exact hx (funext hall)
          obtain ⟨i, hi⟩ := hne_i
          have hcoord := congrFun hsub0 i
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hcoord
          rcases hcoord with hk | hxi
          · omega
          · exact absurd hxi hi
        have hinf : (Set.range (fun k : ℕ => (k : ℤ) • x)).Infinite :=
          Set.infinite_range_of_injective hinj
        exact hinf (hfin.subset hsub)
      · intro n
        have hsub : {x : Lattice d | w x ≤ n} ⊆
            ⋃ k ∈ Finset.range (n + 1), {x : Lattice d | shortest w x = k} := by
          intro x hx
          simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq]
          have hle : shortest w x ≤ n := le_trans (shortest_le_weight w x) hx
          exact ⟨shortest w x, by omega, rfl⟩
        exact ((Finset.range (n + 1)).finite_toSet.biUnion fun k _ => hprop k).subset hsub
    · rintro ⟨hw_pos, hw_fin⟩ n
      let S : Set (Lattice d) := {a : Lattice d | w a ≤ n}
      have hS_fin : S.Finite := hw_fin n
      let Sfin : Finset (Lattice d) := hS_fin.toFinset
      -- Every `x` with `shortest w x = n` is the sum of a list of length `≤ n` with entries in `Sfin`.
      let lists : Finset (List (Lattice d)) :=
        (Finset.range (n + 1)).biUnion fun len =>
          (Fintype.piFinset fun _ : Fin len => Sfin).image List.ofFn
      have hsub : {x : Lattice d | shortest w x = n} ⊆ (lists.image List.sum : Set (Lattice d)) := by
        intro x hx
        obtain ⟨v, hv_sum, hv_cost⟩ := shortest_spec w x
        rw [hx] at hv_cost
        let v' : List (Lattice d) := v.filter (fun a => decide (a ≠ 0))
        have hv'_sum : v'.sum = x := by rw [filter_nonzero_sum, hv_sum]
        have hv'_cost : Cost w v' ≤ n := by
          rw [← hv_cost]; exact filter_nonzero_cost_le w v
        have hv'_ne : ∀ a ∈ v', a ≠ 0 := by
          intro a ha
          have := (List.mem_filter.mp ha).2
          simpa using this
        have hv'_len : v'.length ≤ n := by
          have h1 : v'.length ≤ Cost w v' := by
            unfold Cost
            have hge : ∀ a ∈ v', 1 ≤ w a := fun a ha => hw_pos a (hv'_ne a ha)
            revert hge
            generalize v' = u
            intro hge
            induction u with
            | nil => simp
            | cons a l ih =>
              simp only [List.length_cons, List.map_cons, List.sum_cons]
              have ha1 : 1 ≤ w a := hge a List.mem_cons_self
              have hl : l.length ≤ (l.map w).sum :=
                ih (fun b hb => hge b (List.mem_cons_of_mem a hb))
              omega
          omega
        have hv'_mem : ∀ a ∈ v', a ∈ Sfin := by
          intro a ha
          rw [Set.Finite.mem_toFinset]
          have hle : w a ≤ Cost w v' := by
            unfold Cost
            exact List.single_le_sum (fun _ _ => Nat.zero_le _) (w a) (List.mem_map_of_mem ha)
          exact le_trans hle hv'_cost
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        refine ⟨v', ?_, hv'_sum⟩
        simp only [lists, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        refine ⟨v'.length, by omega, fun i : Fin v'.length => v'[i], ?_, ?_⟩
        · rw [Fintype.mem_piFinset]
          intro i
          exact hv'_mem v'[i] (List.getElem_mem _)
        · exact List.ofFn_getElem
      exact (lists.image List.sum).finite_toSet.subset hsub

end OMA.P_mo_427492

theorem OMA.solution : type_of% @OMA.S_mo_427492.main :=
  OMA.P_mo_427492.solution
