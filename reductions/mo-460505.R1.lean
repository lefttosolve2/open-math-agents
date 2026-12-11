import OMAStatements.S_mo_460505

/-!
For a point outside a line, the lines of its pencil that meet the given
line inject into the points of that line. Thus a pencil of at least `k + 2`
lines has the required two disjoint lines when all lines have `k` points.
The size condition below comes from the count of the points covered by a pencil.
-/

namespace OMA.R_mo_460505_R1

open OMA.S_mo_460505 Set

private theorem lobachevsky_of_pencils {T : Type} [Fintype T] {L : Set (Set T)}
    (hlinear : IsLinearSpace L) (k : ℕ) (hsize : ∀ A ∈ L, A.ncard = k)
    (hpencils : ∀ P, IsPlane L P → ∀ x ∈ P,
      k + 2 ≤ {A ∈ L | x ∈ A ∧ A ⊆ P}.ncard) : IsLobachevsky L := by
  classical
  intro P hP ℓ hℓ _ x hx
  let pencil : Set (Set T) := {A ∈ L | x ∈ A ∧ A ⊆ P}
  let hit : Set (Set T) := {A ∈ pencil | (A ∩ ℓ).Nonempty}
  let contact (A : hit) : ℓ :=
    ⟨A.property.2.choose, A.property.2.choose_spec.2⟩
  have hinj : Function.Injective contact := by
    intro A B he
    have hab : A.property.2.choose = B.property.2.choose := congrArg Subtype.val he
    have hne : x ≠ A.property.2.choose := fun eq => hx.2 (eq.symm ▸ A.property.2.choose_spec.2)
    obtain ⟨C, _, hC⟩ := hlinear.2 x A.property.2.choose hne
    apply Subtype.ext
    exact (hC A.val ⟨A.property.1.1, A.property.1.2.1, A.property.2.choose_spec.1⟩).trans
      (hC B.val ⟨B.property.1.1, B.property.1.2.1, hab.symm ▸ B.property.2.choose_spec.1⟩).symm
  have hhit : hit.ncard ≤ k := by
    rw [← hsize ℓ hℓ]
    exact Nat.card_le_card_of_injective contact hinj
  have hsplit := Set.ncard_sdiff_add_ncard_of_subset (show hit ⊆ pencil from fun _ h => h.1)
  have hlarge : k + 2 ≤ pencil.ncard := hpencils P hP x hx.1
  have havoid : 1 < (pencil \ hit).ncard := by omega
  obtain ⟨A, B, hA, hB, hne⟩ := (Set.one_lt_ncard_iff (s := pencil \ hit)).mp havoid
  refine ⟨A, hA.1.1, B, hB.1.1, hne, hA.1.2.1, hB.1.2.1, ?_, ?_⟩
  · intro y hy
    refine ⟨hA.1.2.2 hy, fun hyℓ => hA.2 ⟨hA.1, y, hy, hyℓ⟩⟩
  · intro y hy
    refine ⟨hB.1.2.2 hy, fun hyℓ => hB.2 ⟨hB.1, y, hy, hyℓ⟩⟩

/-- Construct a balanced geometry with a plane large enough relative to the common line size. -/
def H1 : Prop :=
  ∃ (T : Type) (_ : Fintype T) (L : Set (Set T)) (k : ℕ),
    2 ≤ k ∧ IsLinearSpace L ∧ IsThreeDim L ∧ IsBalanced L ∧
    (∀ A ∈ L, A.ncard = k) ∧
    ∃ P, IsPlane L P ∧ 1 + (k + 2) * (k - 1) ≤ P.ncard

/-- Count the points of the pencil of lines joining a fixed point to the rest of its plane. -/
def H2 : Prop :=
  ∀ (T : Type) [Fintype T] (L : Set (Set T)) (k : ℕ), IsLinearSpace L →
    (∀ A ∈ L, A.ncard = k) → ∀ P, IsPlane L P → ∀ x ∈ P,
      P.ncard ≤ 1 + ({A ∈ L | x ∈ A ∧ A ⊆ P} : Set (Set T)).ncard * (k - 1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_460505.main := by
  rintro ⟨T, hT, L, k, hk, hlinear, hdim, hbal, hsize, Q, hQ, hlarge⟩ hcount
  refine ⟨T, hT, L, hlinear, hdim, hbal, lobachevsky_of_pencils hlinear k hsize ?_⟩
  intro P hP x hx
  have h := hcount T L k hlinear hsize P hP x hx
  rw [hbal.2 P Q hP hQ] at h
  have hmul := Nat.le_of_add_le_add_left (hlarge.trans h)
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

end OMA.R_mo_460505_R1
