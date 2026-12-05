import OMAStatements.S_mo_329901

-- Problem: Coset representatives of a principal congruence subgroup by another principal congruence subgroup
-- Upstream: formal-conjectures statements/mo-329901.lean:0 (declaration OMA.S_mo_329901.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open Matrix CongruenceSubgroup ModularGroup OMA.S_mo_329901
open scoped MatrixGroups

namespace OMA.Sol329901

theorem cand_succ (k : ℕ) (w : ZGroup) :
    w ∈ candidates (k + 1) ↔ w ∈ candidates k ∨ (∃ a ∈ candidates k, S * a = w) ∨
      ∃ a ∈ candidates k, T * a = w := by
  simp [candidates]

theorem cand_mono {j k : ℕ} (h : j ≤ k) (w : ZGroup) (hw : w ∈ candidates j) :
    w ∈ candidates k := by
  induction h with
  | refl => exact hw
  | step _ ih => exact (cand_succ _ _).2 (Or.inl ih)

/-- A strictly growing chain of subsets of a finite type has at least `k + 1` elements at step `k`. -/
theorem card_growth {α : Type*} [Finite α] (R : ℕ → Set α) (mono : ∀ k, R k ⊆ R (k + 1))
    (h0 : (R 0).Nonempty) : ∀ k, (∀ j < k, R j ≠ R (j + 1)) → k + 1 ≤ (R k).ncard := by
  intro k
  induction k with
  | zero => intro _; exact (Set.ncard_pos (Set.toFinite _)).2 h0
  | succ k ih =>
    intro h
    have h1 := ih (fun j hj => h j (by omega))
    have h2 : R k ⊂ R (k + 1) := (mono k).ssubset_of_ne (h k (by omega))
    have h3 := Set.ncard_lt_ncard h2 (Set.toFinite _)
    omega

theorem exists_stable {α : Type*} [Finite α] (R : ℕ → Set α) (mono : ∀ k, R k ⊆ R (k + 1))
    (h0 : (R 0).Nonempty) (n : ℕ) (hn : Nat.card α ≤ n) : ∃ j < n, R j = R (j + 1) := by
  by_contra hc
  push Not at hc
  have h1 := card_growth R mono h0 n hc
  have h2 : (R n).ncard ≤ Nat.card α := Set.ncard_le_card _
  omega

/-- A subset of a finite group containing `1` and stable under left multiplication by the
images of `S` and `T` contains the whole image of `SL(2, ℤ)`. -/
theorem closed_univ {G : Type*} [Group G] [Finite G] (R : Set G) (h1 : (1 : G) ∈ R)
    (φ : ZGroup →* G) (hS : ∀ r ∈ R, φ S * r ∈ R) (hT : ∀ r ∈ R, φ T * r ∈ R)
    (g : ZGroup) : φ g ∈ R := by
  have hpow : ∀ (x : G), (∀ r ∈ R, x * r ∈ R) → ∀ n : ℕ, ∀ r ∈ R, x ^ n * r ∈ R := by
    intro x hx n
    induction n with
    | zero => intro r hr; simpa using hr
    | succ n ih => intro r hr; rw [pow_succ, mul_assoc]; exact ih _ (hx r hr)
  have hinv : ∀ (x : G), (∀ r ∈ R, x * r ∈ R) → ∀ r ∈ R, x⁻¹ * r ∈ R := by
    intro x hx r hr
    have hpos : 0 < orderOf x := orderOf_pos x
    have h2 : x ^ (orderOf x - 1) * x = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
    rw [← eq_inv_of_mul_eq_one_left h2]
    exact hpow x hx _ r hr
  have hall : ∀ g ∈ Subgroup.closure ({S, T} : Set SL(2, ℤ)), ∀ r ∈ R, φ g * r ∈ R := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact hS
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hT
    | one => intro r hr; simpa using hr
    | mul x y _ _ ihx ihy =>
      intro r hr
      rw [map_mul, mul_assoc]
      exact ihx _ (ihy r hr)
    | inv x _ ih =>
      rw [map_inv]
      exact hinv _ ih
  have hg : g ∈ Subgroup.closure ({S, T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top g
  simpa using hall g hg 1 h1

end OMA.Sol329901

open OMA.Sol329901 in
theorem OMA.solution : type_of% @OMA.S_mo_329901.main := by
  intro N M hM hNM
  have part2 : ∀ g w : ZGroup, reduce M g = reduce M w ↔ g⁻¹ * w ∈ Gamma M := by
    intro g w
    rw [Gamma_mem']
    change reduce M g = reduce M w ↔ reduce M (g⁻¹ * w) = 1
    rw [map_mul, map_inv, inv_mul_eq_one]
  refine ⟨?_, part2⟩
  intro g hg
  have : NeZero M := ⟨hM.ne'⟩
  have : Finite SL(2, ZMod M) :=
    Finite.of_injective (fun x : SL(2, ZMod M) => (x.val : Matrix (Fin 2) (Fin 2) (ZMod M)))
      Subtype.val_injective
  have hcard : Nat.card SL(2, ZMod M) ≤ M ^ 4 := by
    have h1 : Nat.card SL(2, ZMod M) ≤ Nat.card (Matrix (Fin 2) (Fin 2) (ZMod M)) :=
      Nat.card_le_card_of_injective
        (fun x : SL(2, ZMod M) => (x.val : Matrix (Fin 2) (Fin 2) (ZMod M))) Subtype.val_injective
    have h2 : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod M)) = M ^ 4 := by
      rw [Nat.card_eq_fintype_card]
      change Fintype.card (Fin 2 → Fin 2 → ZMod M) = M ^ 4
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
    omega
  let R : ℕ → Set SL(2, ZMod M) := fun k => {x | ∃ w ∈ candidates k, reduce M w = x}
  have mono : ∀ k, R k ⊆ R (k + 1) := by
    rintro k x ⟨w, hw, rfl⟩
    exact ⟨w, (cand_succ _ _).2 (Or.inl hw), rfl⟩
  have h0 : (R 0).Nonempty := ⟨1, 1, by simp [candidates], map_one _⟩
  obtain ⟨j, hj, hjeq⟩ := exists_stable R mono h0 (M ^ 4) hcard
  have h1 : (1 : SL(2, ZMod M)) ∈ R j :=
    ⟨1, cand_mono (Nat.zero_le j) 1 (by simp [candidates]), map_one _⟩
  have hS : ∀ r ∈ R j, reduce M S * r ∈ R j := by
    rintro r ⟨w, hw, rfl⟩
    rw [hjeq]
    exact ⟨S * w, (cand_succ _ _).2 (Or.inr (Or.inl ⟨w, hw, rfl⟩)), map_mul _ _ _⟩
  have hT : ∀ r ∈ R j, reduce M T * r ∈ R j := by
    rintro r ⟨w, hw, rfl⟩
    rw [hjeq]
    exact ⟨T * w, (cand_succ _ _).2 (Or.inr (Or.inr ⟨w, hw, rfl⟩)), map_mul _ _ _⟩
  obtain ⟨w, hw, hwg⟩ := closed_univ (R j) h1 (reduce M) hS hT g
  have hgw : g⁻¹ * w ∈ Gamma M := (part2 g w).1 hwg.symm
  have hle : ∀ x : ZGroup, x ∈ Gamma M → x ∈ Gamma N := by
    intro x hx
    rw [Gamma_mem'] at hx ⊢
    have h := congrArg (SpecialLinearGroup.map (ZMod.castHom hNM (ZMod N))) hx
    rw [map_one] at h
    rw [← h]
    ext i j
    simp
  refine ⟨w, cand_mono hj.le w hw, ?_, hgw⟩
  have h3 := (Gamma N).mul_mem hg (hle _ hgw)
  simpa using h3
