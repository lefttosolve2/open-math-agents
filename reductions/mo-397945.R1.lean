import OMAStatements.S_mo_397945

/-! Separate the density bound from the problem of capturing points with small
subsets. Regularity and pseudocharacter then bound the size of each small closure
by coding points with traces of their closed neighborhoods. -/

namespace OMA.R_mo_397945_R1

open Cardinal Set OMA.S_mo_397945
open scoped Topology

private theorem isolating_open_family {X : Type} [TopologicalSpace X] [T3Space X]
    (x : X) : ∃ U : Set (Set X), (∀ u ∈ U, IsOpen u) ∧ ⋂₀ U = {x} ∧ #U ≤ pseudocharacter X := by
  let C : X → Set Cardinal := fun y ↦
    {κ | ∃ U : Set (Set X), (∀ u ∈ U, IsOpen u) ∧ ⋂₀ U = {y} ∧ #U = κ}
  have hC : (C x).Nonempty := by
    refine ⟨#{u : Set X | IsOpen u ∧ x ∈ u}, {u | IsOpen u ∧ x ∈ u}, fun _ h ↦ h.1, ?_, rfl⟩
    ext y
    simp only [mem_sInter, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h _ hu ↦ h ▸ hu.2⟩
    by_contra hne
    exact h {y}ᶜ ⟨isClosed_singleton.isOpen_compl, by simpa [eq_comm] using hne⟩ (by simp)
  obtain ⟨U, hU, hUx, hcard⟩ := csInf_mem hC
  refine ⟨U, hU, hUx, ?_⟩
  rw [hcard]
  exact le_ciSup (Cardinal.bddAbove_of_small (s := range fun y ↦ sInf (C y))) x

private theorem small_closure {X : Type} [TopologicalSpace X] [T3Space X]
    {κ : Cardinal} (hκ : ℵ₀ ≤ κ) (hψ : pseudocharacter X ≤ κ)
    (A : Set X) (hA : #A ≤ κ) : #(closure A) ≤ 2 ^ κ := by
  classical
  choose U hU hopen hcard using fun x : closure A ↦ isolating_open_family (x : X)
  have smallOpen (x : closure A) (u : U x) :
      ∃ W : Set X, (x : X) ∈ W ∧ IsOpen W ∧ closure W ⊆ u.val := by
    have hx : (x : X) ∈ ⋂₀ U x := by rw [hopen x]; exact mem_singleton _
    obtain ⟨W, ⟨hxW, hWo⟩, hWu⟩ := (hasBasis_opens_closure (x : X)).mem_iff.mp
      ((hU x u u.property).mem_nhds (mem_sInter.mp hx u u.property))
    exact ⟨W, hxW, hWo, hWu⟩
  choose W hWx hWo hWu using smallOpen
  let trace (x : closure A) (u : U x) : Set A := (↑) ⁻¹' W x u
  let code (x : closure A) : {S : Set (Set A) // #S ≤ κ} :=
    ⟨range (trace x), (mk_range_le.trans (hcard x)).trans hψ⟩
  have hcode (x : closure A) : ⋂ T : (code x).val, closure (Subtype.val '' T.val) = {(x : X)} := by
    apply Subset.antisymm
    · intro y hy
      have h : y ∈ ⋂₀ U x := by
        apply mem_sInter.mpr
        intro u hu
        let i : U x := ⟨u, hu⟩
        have hy' := mem_iInter.mp hy (⟨trace x i, mem_range_self i⟩ : (code x).val)
        exact hWu x i (closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact hz) hy')
      simpa only [hopen x] using h
    · intro y hy
      obtain rfl := mem_singleton_iff.mp hy
      apply mem_iInter.mpr
      rintro ⟨T, ⟨i, rfl⟩⟩
      have hx := (hWo x i).closure_inter ⟨x.property, hWx x i⟩
      exact closure_mono (by rintro z ⟨hzA, hzW⟩; exact ⟨⟨z, hzA⟩, hzW, rfl⟩) hx
  have hinj : Function.Injective code := by
    intro x y heq
    apply Subtype.ext
    have hs := hcode x
    rw [heq, hcode y] at hs
    exact singleton_injective hs.symm
  have hbase : max #(Set A) ℵ₀ ≤ 2 ^ κ := by
    refine max_le (by rw [mk_set]; exact power_le_power_left two_ne_zero hA) ?_
    exact hκ.trans (le_of_lt (cantor κ))
  calc
    #(closure A) ≤ #{S : Set (Set A) // #S ≤ κ} := mk_le_of_injective hinj
    _ ≤ max #(Set A) ℵ₀ ^ κ := mk_bounded_set_le (Set A) κ
    _ ≤ (2 ^ κ) ^ κ := power_le_power_right hbase
    _ = 2 ^ κ := by rw [← power_mul, mul_eq_max hκ hκ, max_self]

/-- A dense set of the size allowed by the proposed bound. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T3Space X],
    ∃ D : Set X, Dense D ∧ #D ≤ 2 ^ (freeNumber X * pseudocharacter X)

/-- Capture each point by a small subset of a dense set of controlled size. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T3Space X] (D : Set X),
    Dense D → #D ≤ 2 ^ (freeNumber X * pseudocharacter X) →
    ∀ x : X, ∃ A : Set X, A ⊆ D ∧ #A ≤ freeNumber X * pseudocharacter X ∧ x ∈ closure A

theorem main : H1 → H2 → type_of% @OMA.S_mo_397945.main := by
  intro getDense capture X _ _
  let κ := freeNumber X * pseudocharacter X
  obtain ⟨D, hD, hDcard⟩ := getDense X
  by_cases hκ : ℵ₀ ≤ κ
  · let A := {S : Set X // S ⊆ D ∧ #S ≤ κ}
    have hψ : pseudocharacter X ≤ κ := by
      have hF : 1 ≤ freeNumber X := by
        apply Cardinal.one_le_iff_ne_zero.mpr
        intro hz
        exact aleph0_ne_zero (by simpa [κ, hz] using hκ)
      exact le_mul_of_one_le_left zero_le hF
    have hbase : max #D ℵ₀ ≤ 2 ^ κ := max_le hDcard (hκ.trans (le_of_lt (cantor κ)))
    have hA : #A ≤ 2 ^ κ := calc
      #A ≤ max #D ℵ₀ ^ κ := mk_bounded_subset_le D κ
      _ ≤ (2 ^ κ) ^ κ := power_le_power_right hbase
      _ = 2 ^ κ := by rw [← power_mul, mul_eq_max hκ hκ, max_self]
    have hcover : (⋃ S : A, closure S.val) = Set.univ := by
      apply iUnion_eq_univ_iff.mpr
      intro x
      obtain ⟨S, hSD, hS, hx⟩ := capture X D hD hDcard x
      exact ⟨⟨S, hSD, hS⟩, hx⟩
    have hcl (S : A) : #(closure S.val) ≤ 2 ^ κ := small_closure hκ hψ S.val S.property.2
    calc
      #X = #(⋃ S : A, closure S.val) := by rw [hcover, mk_univ]
      _ ≤ #A * ⨆ S : A, #(closure S.val) := mk_iUnion_le _
      _ ≤ (2 ^ κ) * (2 ^ κ) := mul_le_mul' hA (ciSup_le' hcl)
      _ = 2 ^ κ := by
        have hi : ℵ₀ ≤ 2 ^ κ := hκ.trans (le_of_lt (cantor κ))
        rw [mul_eq_max hi hi, max_self]
  · have hcover : D = Set.univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨S, hSD, hS, hx⟩ := capture X D hD hDcard x
      have hfin : S.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hS.trans_lt (lt_of_not_ge hκ))
      exact hSD (hfin.isClosed.closure_eq ▸ hx)
    simpa only [hcover, mk_univ] using hDcard

end OMA.R_mo_397945_R1
