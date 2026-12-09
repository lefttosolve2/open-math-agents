import OMAStatements.S_mo_463506
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Set.Finite.Range

open OMA.S_mo_463506

namespace OMA.P_mo_463506

theorem badPower (S : MemStruct) (hN : Nonempty S.U) (hD : DeExtensionality S) :
    ¬ UsualPowerset S := by
  intro h
  obtain ⟨a⟩ := hN
  obtain ⟨p, hp⟩ := h a
  exact hD a ⟨p, fun y hy => hp y fun z hz => (hy z).mp hz⟩

theorem badFull (S : MemStruct) (hN : Nonempty S.U) (hP : Pairing S) (hD : DeExtensionality S) :
    ¬ FullExtReplacement S := by
  intro h
  obtain ⟨a⟩ := hN
  obtain ⟨p, hp⟩ := hP a a
  obtain ⟨b, hb⟩ := h p (fun _ y => Coext S y a)
    (fun _ y z hy hz t => (hy t).trans (hz t).symm)
  exact hD a ⟨b, fun y hy => hb a ((hp a).mpr (Or.inl rfl)) y hy⟩

theorem laws (S : MemStruct) (hC : Collection S) (hU : UnionAx S) :
    Boundedness S ∧ ExtReplacement S := by
  constructor
  · intro A R h
    obtain ⟨B, hB⟩ := hC A (fun x b => ∀ y, R x y → S.mem y b) h
    obtain ⟨u, hu⟩ := hU B
    exact ⟨u, fun x hx y hy => by
      obtain ⟨b, hb, hby⟩ := hB x hx
      exact (hu y).mpr ⟨b, hb, hby y hy⟩⟩
  · exact fun A R _ h => hC A R h

def code : ℕ ≃ Finset (ℕ × ℕ) :=
  Finset.equivBitIndices.trans Nat.pairEquiv.symm.finsetCongr

def members (a : ℕ × ℕ) : Set (ℕ × ℕ) := code a.1

abbrev model : MemStruct := ⟨ℕ × ℕ, fun z a => z ∈ members a⟩

theorem fin (a : ℕ × ℕ) : (members a).Finite :=
  (code a.1).finite_toSet

theorem repr (s : Set (ℕ × ℕ)) (hs : s.Finite) :
    ∃ a : ℕ × ℕ, members a = s := by
  refine ⟨(code.symm hs.toFinset, 0), ?_⟩
  simp [members, hs.coe_toFinset]

theorem dext : DeExtensionality model := by
  intro A h
  obtain ⟨B, hB⟩ := h
  have hinj : Function.Injective (fun n : ℕ => (A.1, n)) :=
    fun _ _ h => congrArg Prod.snd h
  apply Set.infinite_range_of_injective hinj
  apply (fin B).subset
  rintro _ ⟨n, rfl⟩
  exact hB (A.1, n) (fun _ => Iff.rfl)

theorem noext : ¬ Extensionality model := by
  intro h
  have he : (0, 0) = ((0, 1) : ℕ × ℕ) := h (0, 0) (0, 1) (fun _ => Iff.rfl)
  exact Nat.zero_ne_one (congrArg Prod.snd he)

theorem emptyM : HasEmpty model := by
  obtain ⟨a, ha⟩ := repr ∅ Set.finite_empty
  exact ⟨a, fun z hz => by
    change z ∈ members a at hz
    rw [ha] at hz
    exact hz⟩

theorem pairM : Pairing model := by
  intro a b
  obtain ⟨p, hp⟩ := repr {a, b} ((Set.finite_singleton b).insert a)
  exact ⟨p, fun z => by change z ∈ members p ↔ _; rw [hp]; simp⟩

theorem unionM : UnionAx model := by
  intro A
  obtain ⟨u, hu⟩ := repr (⋃ x ∈ members A, members x) ((fin A).biUnion fun x _ => fin x)
  exact ⟨u, fun z => by change z ∈ members u ↔ ∃ x, x ∈ members A ∧ z ∈ members x
                        rw [hu]; simp only [Set.mem_iUnion, exists_prop]⟩

theorem sepM : Separation model := by
  intro A P
  obtain ⟨b, hb⟩ := repr {z ∈ members A | P z} ((fin A).subset fun _ h => h.1)
  exact ⟨b, fun z => by change z ∈ members b ↔ _; rw [hb]; rfl⟩

theorem repM : Replacement model := by
  intro A R hR
  have hf (x : ℕ × ℕ) : ({y | R x y} : Set (ℕ × ℕ)).Finite :=
    Set.Subsingleton.finite (fun _ hy _ hz => hR x _ _ hy hz)
  obtain ⟨b, hb⟩ := repr (⋃ x ∈ members A, {y | R x y}) ((fin A).biUnion fun x _ => hf x)
  exact ⟨b, fun y => by change y ∈ members b ↔ ∃ x, x ∈ members A ∧ R x y
                        rw [hb]; simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]⟩

theorem collM : Collection model := by
  classical
  intro A R h
  let f (x : members A) : ℕ × ℕ := Classical.choose (h x x.property)
  haveI := (fin A).to_subtype
  obtain ⟨b, hb⟩ := repr (Set.range f) (Set.finite_range f)
  refine ⟨b, fun x hx => ⟨f ⟨x,hx⟩, ?_, Classical.choose_spec (h x hx)⟩⟩
  change f ⟨x,hx⟩ ∈ members b
  rw [hb]
  exact ⟨⟨x,hx⟩, rfl⟩

theorem starM : PowersetStar model := by
  classical
  intro A
  let f (s : {s : Set (ℕ × ℕ) // s ⊆ members A}) : ℕ × ℕ :=
    Classical.choose (repr s ((fin A).subset s.property))
  haveI : Finite {s : Set (ℕ × ℕ) // s ⊆ members A} := (fin A).powerset.to_subtype
  obtain ⟨p, hp⟩ := repr (Set.range f) (Set.finite_range f)
  refine ⟨p, ?_⟩
  intro y hy
  refine ⟨f ⟨members y,hy⟩, ?_, ?_⟩
  · change f ⟨members y,hy⟩ ∈ members p
    rw [hp]
    exact ⟨⟨members y,hy⟩, rfl⟩
  · intro z
    change z ∈ members (f ⟨members y,hy⟩) ↔ z ∈ members y
    have he := Classical.choose_spec (repr (members y) ((fin A).subset hy))
    change members (f ⟨members y,hy⟩) = members y at he
    rw [he]

theorem pos : ∃ x y : model.U, model.mem x y := by
  obtain ⟨p, hp⟩ := pairM (0,0) (0,0)
  exact ⟨(0,0), p, (hp _).mpr (Or.inl rfl)⟩

end OMA.P_mo_463506

open OMA.P_mo_463506

theorem OMA.solution : type_of% @OMA.S_mo_463506.main := by
  have hN : Nonempty model.U := ⟨(0,0)⟩
  have hL := laws model collM unionM
  refine ⟨fun _ => ⟨model, dext, noext, starM, badPower model hN dext, emptyM,
      pairM, unionM, sepM, repM, collM, hL.1, hL.2⟩, badPower, badFull, laws,
      ⟨model, pos, dext, noext, badPower model hN dext, badFull model hN pairM dext,
        emptyM, pairM, unionM⟩, ?_⟩
  let S : MemStruct := ⟨Bool, Eq⟩
  refine ⟨S, ⟨true, true, rfl⟩, ?_, ?_⟩
  · intro x y h
    exact (h x).mp rfl
  · intro h
    exact h true ⟨true, fun y hy => (hy y).mp rfl⟩
