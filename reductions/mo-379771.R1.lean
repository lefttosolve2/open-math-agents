import OMAStatements.S_mo_379771
import Mathlib

/-!
Every changed top-dimensional face of a bistellar move lies in its support.
A vertex degree increases by at most `n + 2` in each move whose support
contains that vertex. A uniform bound on support counts at each vertex gives
a uniform local degree bound even for chains of unbounded length.
-/

namespace OMA.R_mo_379771_R1

open OMA.S_mo_379771 Set
open Relation (ReflTransGen)

private abbrev TriComplex := OMA.S_mo_379771.Complex

private def incident {M : TriComplex} (n : ℕ) (T : MarkedTriangulation M) (v : ℕ) :
    Set (Finset ℕ) := {s ∈ T.complex.faces | s.card = n + 1 ∧ v ∈ s}

private noncomputable def degree {M : TriComplex} (n : ℕ) (T : MarkedTriangulation M) (v : ℕ) : ℕ :=
  (incident n T v).ncard

private def SupportedFlip {M : TriComplex} (n : ℕ) (S : Finset ℕ)
    (T U : MarkedTriangulation M) : Prop :=
  (BistellarMove n T U ∨ BistellarMove n U T) ∧ S.card = n + 2 ∧
    (∀ s ∈ T.complex.faces, s.card = n + 1 → s ∉ U.complex.faces → s ⊆ S) ∧
    (∀ s ∈ U.complex.faces, s.card = n + 1 → s ∉ T.complex.faces → s ⊆ S)

private theorem move_support {M : TriComplex} {n : ℕ} {T U : MarkedTriangulation M}
    (h : BistellarMove n T U) : ∃ S, SupportedFlip n S T U := by
  have hm := h
  obtain ⟨a, b, _, _, _, hab, hcards, hlink, hfaces, _⟩ := h
  refine ⟨a ∪ b, ⟨Or.inl hm, by rw [Finset.card_union_of_disjoint hab, hcards], ?_, ?_⟩⟩
  · intro s hs _ hsU
    have has : a ⊆ s := by
      by_contra hnot
      exact hsU (hfaces.symm ▸ (Or.inl ⟨hs, hnot⟩ : s ∈ _))
    by_cases he : s = a
    · rw [he]
      exact Finset.subset_union_left
    · have hnonempty : (s \ a).Nonempty := by
        apply Finset.sdiff_nonempty.mpr
        exact fun hsa => he (Finset.Subset.antisymm hsa has)
      have hd : Disjoint a (s \ a) := Finset.disjoint_sdiff
      have hsum : a ∪ (s \ a) = s := Finset.union_sdiff_of_subset has
      have hmem : s \ a ∈ link T.complex a := ⟨hnonempty, hd, hsum.symm ▸ hs⟩
      have hsub : s \ a ⊆ b := (hlink ▸ hmem).2.1
      rw [← hsum]
      exact Finset.union_subset_union (fun _ h => h) hsub
  · intro s hs _ hsT
    rcases (hfaces ▸ hs) with hleft | hright
    · exact (hsT hleft.1).elim
    · exact hright.2.1

private theorem reverse_support {M : TriComplex} {n : ℕ} {S : Finset ℕ}
    {T U : MarkedTriangulation M} (h : SupportedFlip n S T U) : SupportedFlip n S U T :=
  ⟨h.1.symm, h.2.1, h.2.2.2, h.2.2.1⟩

private theorem degree_flip {M : TriComplex} {n : ℕ} {S : Finset ℕ}
    {T U : MarkedTriangulation M} (h : BistellarMove n T U ∨ BistellarMove n U T)
    (hsupport : ∀ s ∈ U.complex.faces, s.card = n + 1 → s ∉ T.complex.faces → s ⊆ S)
    (v : ℕ) :
    degree n U v ≤ degree n T v + if v ∈ S then n + 2 else 0 := by
  classical
  by_cases hv : v ∈ S
  · obtain ⟨A, hA⟩ : ∃ A, SupportedFlip n A T U := by
      rcases h with h | h
      · exact move_support h
      · obtain ⟨A, hA⟩ := move_support h
        exact ⟨A, reverse_support hA⟩
    let P : Set (Finset ℕ) := (A.powersetCard (n + 1) : Finset (Finset ℕ))
    have hsub : incident n U v ⊆ incident n T v ∪ P := by
      intro s hs
      by_cases hT : s ∈ T.complex.faces
      · exact Or.inl ⟨hT, hs.2.1, hs.2.2⟩
      · exact Or.inr (Finset.mem_powersetCard.mpr ⟨hA.2.2.2 s hs.1 hs.2.1 hT, hs.2.1⟩)
    have hfin : (incident n T v).Finite := T.complex.finite_faces.subset fun _ hs => hs.1
    have hP : P.ncard = n + 2 := by
      simp only [P, ncard_coe_finset, Finset.card_powersetCard, hA.2.1]
      exact Nat.choose_succ_self_right (n + 1)
    have hcard := (ncard_le_ncard hsub (hfin.union (Finset.finite_toSet _))).trans
      (ncard_union_le _ _)
    simpa [degree, hv, hP] using hcard
  · have hsub : incident n U v ⊆ incident n T v := by
      intro s hs
      refine ⟨?_, hs.2.1, hs.2.2⟩
      by_contra hT
      exact hv (hsupport s hs.1 hs.2.1 hT hs.2.2)
    have hfin : (incident n T v).Finite := T.complex.finite_faces.subset fun _ hs => hs.1
    simpa [degree, hv] using ncard_le_ncard hsub hfin

private def CountedStep {M : TriComplex} (n : ℕ)
    (a b : MarkedTriangulation M × (ℕ → ℕ)) : Prop :=
  ∃ S : Finset ℕ, (BistellarMove n a.1 b.1 ∨ BistellarMove n b.1 a.1) ∧
    (∀ s ∈ b.1.complex.faces, s.card = n + 1 → s ∉ a.1.complex.faces → s ⊆ S) ∧
    ∀ v, b.2 v = a.2 v + if v ∈ S then 1 else 0

private theorem chain_control {M : TriComplex} {n L K : ℕ} {T : MarkedTriangulation M}
    (hT : LocalBound n L T) {a : MarkedTriangulation M × (ℕ → ℕ)}
    (h : ReflTransGen (CountedStep n) (T, fun _ => 0) a) (hK : ∀ v, a.2 v ≤ K) :
    (∀ v, degree n a.1 v ≤ L + a.2 v * (n + 2)) ∧
      ReflTransGen (BoundedStep n (L + K * (n + 2))) T a.1 := by
  induction h with
  | refl =>
    refine ⟨fun v => ?_, .refl⟩
    change degree n T v ≤ L + 0 * (n + 2)
    rw [zero_mul, add_zero]
    exact hT v
  | @tail a b _ hstep ih =>
    obtain ⟨S, hm, hsupp, hcount⟩ := hstep
    have haK (v : ℕ) : a.2 v ≤ K := by
      have hbK := hK v
      rw [hcount v] at hbK
      exact (Nat.le_add_right _ _).trans hbK
    have ha := ih haK
    have hb (v : ℕ) : degree n b.1 v ≤ L + b.2 v * (n + 2) := by
      have hf := degree_flip hm hsupp v
      have hav := ha.1 v
      rw [hcount v]
      by_cases hv : v ∈ S
      · simp only [if_pos hv, Nat.add_mul, one_mul] at hf ⊢
        omega
      · simp only [if_neg hv, add_zero] at hf ⊢
        exact hf.trans hav
    have widen (c : MarkedTriangulation M × (ℕ → ℕ)) (hc : ∀ v, c.2 v ≤ K)
        (hd : ∀ v, degree n c.1 v ≤ L + c.2 v * (n + 2)) :
        LocalBound n (L + K * (n + 2)) c.1 :=
      fun v => (hd v).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hc v)) _)
    exact ⟨hb, ha.2.tail ⟨widen a haK ha.1, widen b hK hb, Or.inr hm⟩⟩

/-- Join isotopic representatives by a chain in which each vertex belongs to
new top-dimensional faces in at most a uniformly bounded number of steps. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : TriComplex), ClosedConnectedPL n M →
    ∀ L : ℕ, ∃ K : ℕ, ∀ (T U : MarkedTriangulation M),
      LocalBound n L T → LocalBound n L U →
      ∃ (T' U' : MarkedTriangulation M) (c : ℕ → ℕ),
        Isotopic T T' ∧ Isotopic U' U ∧ (∀ v, c v ≤ K) ∧
        ReflTransGen (CountedStep n) (T', fun _ => 0) (U', c)

/-- An ambient isotopy carrying the entire collection of marked simplex images
preserves the local degree bound. -/
def H2 : Prop :=
  ∀ (n B : ℕ) (M : TriComplex) (T U : MarkedTriangulation M),
    Isotopic T U → LocalBound n B T → LocalBound n B U

theorem main : H1 → H2 → type_of% @OMA.S_mo_379771.main := by
  intro hchain hiso n M hM L
  obtain ⟨K, hK⟩ := hchain n M hM L
  refine ⟨L + K * (n + 2), Nat.le_add_right _ _, ?_⟩
  intro T U hT hU
  obtain ⟨T', U', c, hiT, hiU, hc, h⟩ := hK T U hT hU
  have hT' := hiso n L M T T' hiT hT
  have hTU := chain_control hT' h hc
  have hw (A : MarkedTriangulation M) (hA : LocalBound n L A) :
      LocalBound n (L + K * (n + 2)) A := fun v => (hA v).trans (Nat.le_add_right _ _)
  have hU' : LocalBound n (L + K * (n + 2)) U' :=
    fun v => (hTU.1 v).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hc v)) _)
  exact (hTU.2.head ⟨hw T hT, hw T' hT', Or.inl hiT⟩).tail ⟨hU', hw U hU, Or.inl hiU⟩

end OMA.R_mo_379771_R1
