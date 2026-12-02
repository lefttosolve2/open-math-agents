import OMAStatements.S_mo_512148

/-!
# Counterexample to the `6 m^(2/3)` union-family lower bound

Take `m = 250` indexed by `Fin 5 × Fin 50` over three disjoint 5-element sets
`A_B, A_C, A_D` whose union is `A`, together with three disjoint 50-element sets
`U_B, U_C, U_D` whose union is `U`. Setting `B(a, t) = {a_B} ∪ (U \ {u_B(t)})` and
analogously for `C` and `D` produces three pairwise disjoint injective families of size
`250` satisfying all disjointness, incomparability, and cross-family union conditions.
Because `(U \ {u_X(t)}) ∪ (U \ {u_Y(s)}) = U` for distinct families `X ≠ Y`, the
generated union family has at most `3 * 50 + 3 * 25 = 225` members, whereas
`min (250, 6 * 250^(2/3)) > 225`.
-/

namespace OMA.Proof_mo_512148

open OMA.S_mo_512148

inductive Elem : Type
  | aB : Fin 5 → Elem
  | aC : Fin 5 → Elem
  | aD : Fin 5 → Elem
  | uB : Fin 50 → Elem
  | uC : Fin 50 → Elem
  | uD : Fin 50 → Elem
  deriving DecidableEq

def A : Set Elem :=
  { e | (∃ a, e = .aB a) ∨ (∃ b, e = .aC b) ∨ (∃ c, e = .aD c) }

def U : Set Elem :=
  { e | (∃ t, e = .uB t) ∨ (∃ t, e = .uC t) ∨ (∃ t, e = .uD t) }

@[simp] lemma mem_A_aB (a : Fin 5) : Elem.aB a ∈ A := by simp [A]
@[simp] lemma mem_A_aC (b : Fin 5) : Elem.aC b ∈ A := by simp [A]
@[simp] lemma mem_A_aD (c : Fin 5) : Elem.aD c ∈ A := by simp [A]
@[simp] lemma not_mem_A_uB (t : Fin 50) : Elem.uB t ∉ A := by simp [A]
@[simp] lemma not_mem_A_uC (t : Fin 50) : Elem.uC t ∉ A := by simp [A]
@[simp] lemma not_mem_A_uD (t : Fin 50) : Elem.uD t ∉ A := by simp [A]

@[simp] lemma not_mem_U_aB (a : Fin 5) : Elem.aB a ∉ U := by simp [U]
@[simp] lemma not_mem_U_aC (b : Fin 5) : Elem.aC b ∉ U := by simp [U]
@[simp] lemma not_mem_U_aD (c : Fin 5) : Elem.aD c ∉ U := by simp [U]
@[simp] lemma mem_U_uB (t : Fin 50) : Elem.uB t ∈ U := by simp [U]
@[simp] lemma mem_U_uC (t : Fin 50) : Elem.uC t ∈ U := by simp [U]
@[simp] lemma mem_U_uD (t : Fin 50) : Elem.uD t ∈ U := by simp [U]

def eIdx : Fin 250 ≃ Fin 5 × Fin 50 :=
  (finProdFinEquiv (m := 5) (n := 50)).symm

def B' (p : Fin 5 × Fin 50) : Set Elem := { .aB p.1 } ∪ (U \ { .uB p.2 })
def C' (p : Fin 5 × Fin 50) : Set Elem := { .aC p.1 } ∪ (U \ { .uC p.2 })
def D' (p : Fin 5 × Fin 50) : Set Elem := { .aD p.1 } ∪ (U \ { .uD p.2 })

def B (i : Fin 250) : Set Elem := B' (eIdx i)
def C (i : Fin 250) : Set Elem := C' (eIdx i)
def D (i : Fin 250) : Set Elem := D' (eIdx i)

lemma B'_injective : Function.Injective B' := by
  rintro ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ h
  have ha : Elem.aB a₁ ∈ B' ⟨a₂, t₂⟩ := by
    rw [← h]; simp [B']
  have ha' : a₁ = a₂ := by simpa [B'] using ha
  have ht : Elem.uB t₁ ∉ B' ⟨a₂, t₂⟩ := by
    rw [← h]; simp [B']
  have ht' : t₁ = t₂ := by
    by_contra hne
    exact ht (Or.inr ⟨mem_U_uB t₁, by simp [hne]⟩)
  subst ha'; subst ht'; rfl

lemma C'_injective : Function.Injective C' := by
  rintro ⟨b₁, t₁⟩ ⟨b₂, t₂⟩ h
  have hb : Elem.aC b₁ ∈ C' ⟨b₂, t₂⟩ := by
    rw [← h]; simp [C']
  have hb' : b₁ = b₂ := by simpa [C'] using hb
  have ht : Elem.uC t₁ ∉ C' ⟨b₂, t₂⟩ := by
    rw [← h]; simp [C']
  have ht' : t₁ = t₂ := by
    by_contra hne
    exact ht (Or.inr ⟨mem_U_uC t₁, by simp [hne]⟩)
  subst hb'; subst ht'; rfl

lemma D'_injective : Function.Injective D' := by
  rintro ⟨c₁, t₁⟩ ⟨c₂, t₂⟩ h
  have hc : Elem.aD c₁ ∈ D' ⟨c₂, t₂⟩ := by
    rw [← h]; simp [D']
  have hc' : c₁ = c₂ := by simpa [D'] using hc
  have ht : Elem.uD t₁ ∉ D' ⟨c₂, t₂⟩ := by
    rw [← h]; simp [D']
  have ht' : t₁ = t₂ := by
    by_contra hne
    exact ht (Or.inr ⟨mem_U_uD t₁, by simp [hne]⟩)
  subst hc'; subst ht'; rfl

lemma B_injective : Function.Injective B := B'_injective.comp eIdx.injective
lemma C_injective : Function.Injective C := C'_injective.comp eIdx.injective
lemma D_injective : Function.Injective D := D'_injective.comp eIdx.injective

lemma A_ne_B (i : Fin 250) : A ≠ B i := by
  intro h
  have hmem : Elem.uC 0 ∈ A := by
    rw [h]; exact Or.inr ⟨mem_U_uC 0, by simp⟩
  exact not_mem_A_uC 0 hmem

lemma A_ne_C (i : Fin 250) : A ≠ C i := by
  intro h
  have hmem : Elem.uB 0 ∈ A := by
    rw [h]; exact Or.inr ⟨mem_U_uB 0, by simp⟩
  exact not_mem_A_uB 0 hmem

lemma A_ne_D (i : Fin 250) : A ≠ D i := by
  intro h
  have hmem : Elem.uB 0 ∈ A := by
    rw [h]; exact Or.inr ⟨mem_U_uB 0, by simp⟩
  exact not_mem_A_uB 0 hmem

lemma inter_ABC (i j : Fin 250) : A ∩ B i ∩ C j = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hxA, hxB⟩, hxC⟩
  cases x <;> simp [A, B, B', C, C', U] at hxA hxB hxC

lemma inter_ABD (i j : Fin 250) : A ∩ B i ∩ D j = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hxA, hxB⟩, hxD⟩
  cases x <;> simp [A, B, B', D, D', U] at hxA hxB hxD

lemma inter_ACD (i j : Fin 250) : A ∩ C i ∩ D j = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hxA, hxC⟩, hxD⟩
  cases x <;> simp [A, C, C', D, D', U] at hxA hxC hxD

lemma incomp_A_B (i : Fin 250) : Incomparable A (B i) := by
  constructor
  · intro h
    have : Elem.aC 0 ∈ B i := h (mem_A_aC 0)
    simp [B, B'] at this
  · intro h
    have : Elem.uC 0 ∈ A := h (Or.inr ⟨mem_U_uC 0, by simp⟩)
    exact not_mem_A_uC 0 this

lemma incomp_A_C (i : Fin 250) : Incomparable A (C i) := by
  constructor
  · intro h
    have : Elem.aB 0 ∈ C i := h (mem_A_aB 0)
    simp [C, C'] at this
  · intro h
    have : Elem.uB 0 ∈ A := h (Or.inr ⟨mem_U_uB 0, by simp⟩)
    exact not_mem_A_uB 0 this

lemma incomp_A_D (i : Fin 250) : Incomparable A (D i) := by
  constructor
  · intro h
    have : Elem.aB 0 ∈ D i := h (mem_A_aB 0)
    simp [D, D'] at this
  · intro h
    have : Elem.uB 0 ∈ A := h (Or.inr ⟨mem_U_uB 0, by simp⟩)
    exact not_mem_A_uB 0 this

lemma incomp_B_C (i j : Fin 250) : Incomparable (B i) (C j) := by
  constructor
  · intro h
    have : Elem.aB (eIdx i).1 ∈ C j := h (Or.inl rfl)
    simp [C, C'] at this
  · intro h
    have : Elem.aC (eIdx j).1 ∈ B i := h (Or.inl rfl)
    simp [B, B'] at this

lemma incomp_B_D (i j : Fin 250) : Incomparable (B i) (D j) := by
  constructor
  · intro h
    have : Elem.aB (eIdx i).1 ∈ D j := h (Or.inl rfl)
    simp [D, D'] at this
  · intro h
    have : Elem.aD (eIdx j).1 ∈ B i := h (Or.inl rfl)
    simp [B, B'] at this

lemma incomp_C_D (i j : Fin 250) : Incomparable (C i) (D j) := by
  constructor
  · intro h
    have : Elem.aC (eIdx i).1 ∈ D j := h (Or.inl rfl)
    simp [D, D'] at this
  · intro h
    have : Elem.aD (eIdx j).1 ∈ C i := h (Or.inl rfl)
    simp [C, C'] at this

lemma range_BC_empty : Set.range B ∩ Set.range C = ∅ := by
  ext X
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨i, rfl⟩, ⟨j, hij⟩⟩
  have hmem : Elem.aB (eIdx i).1 ∈ C j := by rw [hij]; exact Or.inl rfl
  simp [C, C'] at hmem

lemma range_BD_empty : Set.range B ∩ Set.range D = ∅ := by
  ext X
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨i, rfl⟩, ⟨j, hij⟩⟩
  have hmem : Elem.aB (eIdx i).1 ∈ D j := by rw [hij]; exact Or.inl rfl
  simp [D, D'] at hmem

lemma range_CD_empty : Set.range C ∩ Set.range D = ∅ := by
  ext X
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨i, rfl⟩, ⟨j, hij⟩⟩
  have hmem : Elem.aC (eIdx i).1 ∈ D j := by rw [hij]; exact Or.inl rfl
  simp [D, D'] at hmem

lemma union_BC_ne_CD (i j r s : Fin 250) : B i ∪ C j ≠ C r ∪ D s := by
  intro h
  have hmem : Elem.aB (eIdx i).1 ∈ C r ∪ D s := by
    rw [← h]; exact Or.inl (Or.inl rfl)
  simp [C, C', D, D'] at hmem

lemma union_BD_ne_CD (i j r s : Fin 250) : B i ∪ D j ≠ C r ∪ D s := by
  intro h
  have hmem : Elem.aB (eIdx i).1 ∈ C r ∪ D s := by
    rw [← h]; exact Or.inl (Or.inl rfl)
  simp [C, C', D, D'] at hmem

lemma union_BD_ne_BC (i j r s : Fin 250) : B i ∪ D j ≠ B r ∪ C s := by
  intro h
  have hmem : Elem.aD (eIdx j).1 ∈ B r ∪ C s := by
    rw [← h]; exact Or.inr (Or.inl rfl)
  simp [B, B', C, C'] at hmem

lemma A_union_B' (p : Fin 5 × Fin 50) : A ∪ B' p = A ∪ (U \ { .uB p.2 }) := by
  ext x; cases x <;> simp [A, U, B']

lemma A_union_C' (p : Fin 5 × Fin 50) : A ∪ C' p = A ∪ (U \ { .uC p.2 }) := by
  ext x; cases x <;> simp [A, U, C']

lemma A_union_D' (p : Fin 5 × Fin 50) : A ∪ D' p = A ∪ (U \ { .uD p.2 }) := by
  ext x; cases x <;> simp [A, U, D']

lemma B'_union_C' (p q : Fin 5 × Fin 50) : B' p ∪ C' q = { .aB p.1, .aC q.1 } ∪ U := by
  ext x; cases x <;> simp [U, B', C']

lemma B'_union_D' (p q : Fin 5 × Fin 50) : B' p ∪ D' q = { .aB p.1, .aD q.1 } ∪ U := by
  ext x; cases x <;> simp [U, B', D']

lemma C'_union_D' (p q : Fin 5 × Fin 50) : C' p ∪ D' q = { .aC p.1, .aD q.1 } ∪ U := by
  ext x; cases x <;> simp [U, C', D']

abbrev Idx := (Fin 3 × Fin 50) ⊕ (Fin 3 × Fin 5 × Fin 5)

def cover : Idx → Set Elem
  | Sum.inl (0, t) => A ∪ (U \ { .uB t })
  | Sum.inl (1, t) => A ∪ (U \ { .uC t })
  | Sum.inl (2, t) => A ∪ (U \ { .uD t })
  | Sum.inr (0, a, b) => { .aB a, .aC b } ∪ U
  | Sum.inr (1, a, c) => { .aB a, .aD c } ∪ U
  | Sum.inr (2, b, c) => { .aC b, .aD c } ∪ U

lemma genFamily_subset_cover : genFamily A B C D ⊆ cover '' Set.univ := by
  intro X hX
  rcases hX with ⟨i, h | h | h⟩ | ⟨i, j, h | h | h⟩
  · refine ⟨Sum.inl (0, (eIdx i).2), Set.mem_univ _, ?_⟩
    rw [h, B, A_union_B']; rfl
  · refine ⟨Sum.inl (1, (eIdx i).2), Set.mem_univ _, ?_⟩
    rw [h, C, A_union_C']; rfl
  · refine ⟨Sum.inl (2, (eIdx i).2), Set.mem_univ _, ?_⟩
    rw [h, D, A_union_D']; rfl
  · refine ⟨Sum.inr (0, (eIdx i).1, (eIdx j).1), Set.mem_univ _, ?_⟩
    rw [h, B, C, B'_union_C']; rfl
  · refine ⟨Sum.inr (1, (eIdx i).1, (eIdx j).1), Set.mem_univ _, ?_⟩
    rw [h, B, D, B'_union_D']; rfl
  · refine ⟨Sum.inr (2, (eIdx i).1, (eIdx j).1), Set.mem_univ _, ?_⟩
    rw [h, C, D, C'_union_D']; rfl

lemma genFamily_ncard_le : (genFamily A B C D).ncard ≤ 225 := by
  calc (genFamily A B C D).ncard
      ≤ (cover '' Set.univ).ncard := Set.ncard_le_ncard genFamily_subset_cover (Set.toFinite _)
    _ ≤ (Set.univ : Set Idx).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = 225 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      simp [Idx]

end OMA.Proof_mo_512148

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512148.main) := by
  intro hmain
  have h := hmain OMA.Proof_mo_512148.Elem 250 OMA.Proof_mo_512148.A
    OMA.Proof_mo_512148.B OMA.Proof_mo_512148.C OMA.Proof_mo_512148.D
    OMA.Proof_mo_512148.B_injective OMA.Proof_mo_512148.C_injective OMA.Proof_mo_512148.D_injective
    (fun i => ⟨OMA.Proof_mo_512148.A_ne_B i, OMA.Proof_mo_512148.A_ne_C i,
      OMA.Proof_mo_512148.A_ne_D i⟩)
    (fun i j => ⟨OMA.Proof_mo_512148.inter_ABC i j, OMA.Proof_mo_512148.inter_ABD i j,
      OMA.Proof_mo_512148.inter_ACD i j⟩)
    (fun i => ⟨OMA.Proof_mo_512148.incomp_A_B i, OMA.Proof_mo_512148.incomp_A_C i,
      OMA.Proof_mo_512148.incomp_A_D i⟩)
    (fun i j => ⟨fun _ => OMA.Proof_mo_512148.incomp_B_C i j,
      fun _ => OMA.Proof_mo_512148.incomp_B_D i j,
      fun _ => OMA.Proof_mo_512148.incomp_C_D i j⟩)
    (by
      dsimp only
      rw [OMA.Proof_mo_512148.range_BC_empty, Set.empty_inter,
        OMA.Proof_mo_512148.range_BD_empty, OMA.Proof_mo_512148.range_CD_empty]
      exact ⟨rfl, rfl, rfl⟩)
    (fun i j r s =>
      ⟨fun h1 => absurd h1 (OMA.Proof_mo_512148.union_BC_ne_CD i j r s),
       fun h1 => absurd h1 (OMA.Proof_mo_512148.union_BD_ne_CD i j r s),
       fun h1 => absurd h1 (OMA.Proof_mo_512148.union_BD_ne_BC i j r s)⟩)
  have hle : ((OMA.S_mo_512148.genFamily OMA.Proof_mo_512148.A
      OMA.Proof_mo_512148.B OMA.Proof_mo_512148.C OMA.Proof_mo_512148.D).ncard : ℝ) ≤ 225 := by
    exact_mod_cast OMA.Proof_mo_512148.genFamily_ncard_le
  have hmin : min (250 : ℝ) (6 * (250 : ℝ) ^ ((2 : ℝ) / 3)) ≤ 225 := le_trans h hle
  rcases min_le_iff.mp hmin with h1 | h2
  · norm_num at h1
  · have h3 : (6 * (250 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 ≤ (225 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h2 3
    have hlhs : (6 * (250 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 216 * 250 ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((250 : ℝ) ^ ((2 : ℝ) / 3)) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 250)]
      norm_num
    rw [hlhs] at h3
    norm_num at h3
