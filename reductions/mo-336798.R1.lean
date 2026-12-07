import OMAStatements.S_mo_336798
import Mathlib.Data.Fintype.EquivFin

-- Credit: @sunidhiashtekar
namespace OMA.R_mo_336798_R1

open Classical
open OMA.S_mo_336798

private noncomputable def flags {n} (G : SimpleGraph (Fin n)) (a : Triple n) (x : Fin n) :
    Finset (Bool × Fin 3) :=
  Finset.univ.filter fun p => if p.1 then G.Adj x (a p.2) else x = a p.2

private theorem forced {n} (s : Finset (Bool × Fin 3)) {i} (hi : (false,i) ∈ s)
    (G : SimpleGraph (Fin n)) (a : Triple n) :
    (Finset.univ.filter (fun x => s ⊆ flags G a x)).card =
      if s ⊆ flags G a (a i) then 1 else 0 := by
  have eqv (x : Fin n) : s ⊆ flags G a x ↔ x = a i ∧ s ⊆ flags G a (a i) := by
    constructor
    · intro hs
      have h : x = a i := by simpa [flags] using hs hi
      exact ⟨h,h ▸ hs⟩
    · rintro ⟨rfl,hs⟩
      exact hs
  by_cases h : s ⊆ flags G a (a i)
  · have one : Finset.univ.filter (fun x => s ⊆ flags G a x) = {a i} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_singleton, eqv x]
      simp [h]
    rw [one, Finset.card_singleton, if_pos h]
  · have none : Finset.univ.filter (fun x => s ⊆ flags G a x) = ∅ := by
      ext x
      rw [Finset.mem_filter, eqv x]
      simp [h]
    rw [none, Finset.card_empty, if_neg h]

/-- Find an asymmetric graph for which positive adjacency intersections of at most
three marked vertices have sizes determined by their initial type. -/
def H1 : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n ∧
    (∀ (f : G ≃g G) (v : Fin n), f v = v) ∧
    ∀ a b : OMA.S_mo_336798.Triple n,
      OMA.S_mo_336798.initialColor G a = OMA.S_mo_336798.initialColor G b → ∀ I : Finset (Fin 3),
      (Finset.univ.filter (fun x => ∀ i ∈ I, G.Adj x (a i))).card =
      (Finset.univ.filter (fun x => ∀ i ∈ I, G.Adj x (b i))).card

/-- Positive intersection counts determine the joint distribution of six binary
observations, up to a permutation of the underlying sample space. -/
def H2 : Prop :=
  ∀ (n : ℕ) (f g : Fin n → Finset (Bool × Fin 3)),
    (∀ s, (Finset.univ.filter (fun x => s ⊆ f x)).card =
          (Finset.univ.filter (fun x => s ⊆ g x)).card) →
    ∃ e : Fin n ≃ Fin n, ∀ x, f x = g (e x)

theorem main : H1 → H2 → type_of% @OMA.S_mo_336798.main := by
  rintro ⟨n,G,hn,rigid,counts⟩ transport
  refine ⟨n,G,hn,rigid,?_⟩
  intro a b hab
  have heq (i j) : (a i = a j) = (b i = b j) :=
    congrArg Prod.fst (congrFun (congrFun hab i) j)
  have hadj (i j) : G.Adj (a i) (a j) = G.Adj (b i) (b j) :=
    congrArg Prod.snd (congrFun (congrFun hab i) j)
  have marked (i) : flags G a (a i) = flags G b (b i) := by
    ext ⟨d,j⟩
    cases d <;> simp [flags,heq,hadj]
  obtain ⟨e,he⟩ := transport n (flags G a) (flags G b) (by
    intro s
    by_cases h : ∃ i, (false,i) ∈ s
    · obtain ⟨i,hi⟩ := h
      rw [forced s hi G a,forced s hi G b,marked]
    · let I := Finset.univ.filter fun i : Fin 3 => (true,i) ∈ s
      have pure (t : Triple n) (x : Fin n) :
          s ⊆ flags G t x ↔ ∀ i ∈ I, G.Adj x (t i) := by
        constructor
        · intro hs i hi
          have hm : (true,i) ∈ s := (Finset.mem_filter.mp hi).2
          simpa [flags] using hs hm
        · intro ha ⟨d,i⟩ hi
          cases d with
          | false => exact (h ⟨i,hi⟩).elim
          | true => simpa [flags] using ha i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
      simpa only [pure] using counts a b hab I)
  have eqflag (x i) : (x = a i) = (e x = b i) := by
    simpa [flags] using congrArg (fun s : Finset (Bool × Fin 3) => (false,i) ∈ s) (he x)
  have adjflag (x i) : G.Adj x (a i) = G.Adj (e x) (b i) := by
    simpa [flags] using congrArg (fun s : Finset (Bool × Fin 3) => (true,i) ∈ s) (he x)
  let record (t : Triple n) (x : Fin n) := fun i => initialColor G (Function.update t i x)
  have agree (x) : record a x = record b (e x) := by
    funext i j k
    by_cases hj : j = i <;> by_cases hk : k = i
    · subst j; subst k; simp [record,initialColor]
    · subst j; simp [record,initialColor, hk,eqflag,adjflag]
    · subst k
      simpa [record,initialColor,hj,eq_comm,G.adj_comm] using
        congrArg₂ Prod.mk (eqflag x j) (adjflag x j)
    · simpa [record,initialColor,hj,hk] using congrFun (congrFun hab j) k
  change Multiset.map (record a) Finset.univ.val = Multiset.map (record b) Finset.univ.val
  rw [show record a = record b ∘ e from funext agree, ← Multiset.map_map,
      Multiset.map_univ_val_equiv]

end OMA.R_mo_336798_R1
