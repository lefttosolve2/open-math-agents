import OMAStatements.S_mo_472465

namespace OMA.TransversalProof

open Function OMA.S_mo_472465

/-- A set of routes through distinct intermediate vertices to distinct endpoints. -/
def Through {D P S : Type*} (L : D → P → Prop) (R : P → S → Prop) : Prop :=
  ∃ (j : D → P) (x : D → S), Injective j ∧ Injective x ∧ ∀ d, L d (j d) ∧ R (j d) (x d)

/-- Each intermediate vertex gets a left and a right copy. The bypass between
the two copies lets an unused intermediate vertex match to itself. -/
def adj {D P S : Type*} (L : D → P → Prop) (R : P → S → Prop) :
    D ⊕ P → P ⊕ S → Prop
  | .inl d, .inl p => L d p
  | .inl _, .inr _ => False
  | .inr p, .inl q => p = q
  | .inr p, .inr s => R p s

/-- Splitting the intermediate vertices converts disjoint routes into a single
matching that covers every vertex on the left. -/
theorem route_iff {D P S : Type*} (L : D → P → Prop) (R : P → S → Prop) :
    Through L R ↔ ∃ f : D ⊕ P → P ⊕ S, Injective f ∧ ∀ a, adj L R a (f a) := by
  classical
  constructor
  · rintro ⟨j, x, hj, hx, h⟩
    let g (p : P) : P ⊕ S :=
      if t : ∃ d, j d = p then .inr (x t.choose) else .inl p
    have used (d : D) : g (j d) = .inr (x d) := by
      simp only [g, dif_pos (show ∃ a, j a = j d from ⟨d, rfl⟩)]
      exact congrArg (fun a => Sum.inr (x a)) (hj (Exists.choose_spec (show ∃ a, j a = j d from ⟨d, rfl⟩)))
    refine ⟨Sum.elim (fun d => Sum.inl (j d)) g, ?_, ?_⟩
    · intro a b he
      cases a with
      | inl d =>
        cases b with
        | inl e => exact congrArg Sum.inl (hj (Sum.inl.inj he))
        | inr q =>
          change Sum.inl (j d) = g q at he
          by_cases t : ∃ e, j e = q
          · simp [g,t] at he
          · exact (t ⟨d, Sum.inl.inj (he.trans (by simp [g,t]))⟩).elim
      | inr p =>
        cases b with
        | inl e =>
          change g p = Sum.inl (j e) at he
          by_cases t : ∃ d, j d = p
          · simp [g,t] at he
          · exact (t ⟨e, Sum.inl.inj (he.symm.trans (by simp [g,t]))⟩).elim
        | inr q =>
          change g p = g q at he
          by_cases hp : ∃ d, j d = p
          · obtain ⟨d,rfl⟩ := hp
            by_cases hq : ∃ e, j e = q
            · obtain ⟨e,rfl⟩ := hq
              rw [used, used] at he
              exact congrArg (fun a => Sum.inr (j a)) (hx (Sum.inr.inj he))
            · simp [used,g,hq] at he
          · by_cases hq : ∃ e, j e = q
            · obtain ⟨e,rfl⟩ := hq
              rw [used] at he
              simp [g,hp] at he
            · simpa [g,hp,hq] using he
    · intro a
      cases a with
      | inl d => exact (h d).1
      | inr p =>
        change adj L R (.inr p) (g p)
        by_cases t : ∃ d, j d = p
        · obtain ⟨d,rfl⟩ := t
          rw [used]
          exact (h d).2
        · simp [g,t,adj]
  · rintro ⟨f, hf, ha⟩
    have first (d : D) : ∃ p, f (.inl d) = .inl p ∧ L d p := by
      have t := ha (.inl d)
      cases he : f (.inl d) with
      | inl p => exact ⟨p,rfl,by simpa [he,adj] using t⟩
      | inr s => simp [he,adj] at t
    choose j hj hL using first
    have second (d : D) : ∃ s, f (.inr (j d)) = .inr s ∧ R (j d) s := by
      have t := ha (.inr (j d))
      cases he : f (.inr (j d)) with
      | inr s => exact ⟨s,rfl,by simpa [he,adj] using t⟩
      | inl p =>
        have hp : j d = p := by simpa [he,adj] using t
        have bad : (Sum.inl d : D ⊕ P) = .inr (j d) := hf ((hj d).trans (he.trans (congrArg Sum.inl hp.symm)).symm)
        cases bad
    choose x hx hR using second
    have ji : Injective j := fun {a b} h =>
      Sum.inl.inj (hf ((hj a).trans ((congrArg Sum.inl h).trans (hj b).symm)))
    refine ⟨j,x,ji,?_,fun d => ⟨hL d,hR d⟩⟩
    intro a b h
    exact ji (Sum.inr.inj (hf ((hx a).trans ((congrArg Sum.inr h).trans (hx b).symm))))

end OMA.TransversalProof
namespace OMA.TransversalProof

open Function OMA.S_mo_472465

def eligible {m : ℕ} {I S : Type*} (A B : I → Finset S) (π : Fin m → Equiv.Perm I)
    (p : Fin m × I) (s : S) : Prop := s ∈ A p.2 ∧ s ∈ B (π p.1 p.2)

/-- Within each color the bijection between the used rows and the used
columns extends to a permutation of all indices. -/
theorem packing_iff {m : ℕ} {I S : Type*} (A B : I → Finset S) (k : Fin m → ℕ) :
    HasPacking A B k ↔ ∃ π : Fin m → Equiv.Perm I,
      Through (fun (d : Slots k) (p : Fin m × I) => d.1 = p.1) (eligible A B π) := by
  classical
  constructor
  · rintro ⟨x,hx,h⟩
    choose i j hi hj hm using h
    choose π hπ using fun c => Equiv.Perm.exists_extending_pair (i c) (j c) (hi c) (hj c)
    refine ⟨π,fun d => (d.1,i d.1 d.2),x,?_,hx,?_⟩
    · rintro ⟨c,a⟩ ⟨e,b⟩ he
      have hc : c = e := congrArg Prod.fst he
      subst e
      exact congrArg (Sigma.mk c) (hi c (congrArg Prod.snd he))
    · rintro ⟨c,d⟩
      exact ⟨rfl,(hm c d).1,by simpa [hπ] using (hm c d).2⟩
  · rintro ⟨π,j,x,hj,hx,h⟩
    refine ⟨x,hx,fun c => ?_⟩
    let row (d : Fin (k c)) := (j ⟨c,d⟩).2
    have row_eq (d : Fin (k c)) : j ⟨c,d⟩ = (c,row d) :=
      Prod.ext (h ⟨c,d⟩).1.symm rfl
    have hi : Injective row := by
      intro a b hab
      have he : j ⟨c,a⟩ = j ⟨c,b⟩ := by rw [row_eq,row_eq,hab]
      simpa using hj he
    refine ⟨row,fun d => π c (row d),hi,(π c).injective.comp hi,fun d => ?_⟩
    have hd := (h ⟨c,d⟩).2
    simpa only [row_eq,eligible] using hd

theorem cuts_iff {m : ℕ} {I S : Type*} [Fintype I] [Fintype S]
    [DecidableEq I] [DecidableEq S] (A B : I → Finset S) (k : Fin m → ℕ)
    (hA : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hB : Pairwise (fun i j => Disjoint (B i) (B j))) (π : Fin m → Equiv.Perm I) :
    Through (fun (d : Slots k) (p : Fin m × I) => d.1 = p.1) (eligible A B π) ↔
    ∀ (U : Finset (Slots k)) (H : Finset (Fin m × I)),
      U.card + H.card ≤ (H ∪ (U.image Sigma.fst ×ˢ (Finset.univ : Finset I))).card +
        ∑ p ∈ H.image (fun r => (r.2, π r.1 r.2)), (A p.1 ∩ B p.2).card := by
  classical
  let rel := adj (fun (d : Slots k) (p : Fin m × I) => d.1 = p.1) (eligible A B π)
  let cell (r : Fin m × I) := (r.2, π r.1 r.2)
  let block (p : I × I) := A p.1 ∩ B p.2
  -- Left slots see their color-row pairs. A left intermediate vertex sees
  -- its bypass and the actual ground elements in its intersection cell.
  have splitN (U : Finset (Slots k)) (H : Finset (Fin m × I)) :
      (Finset.univ.filter (fun b => ∃ a ∈ U.disjSum H, rel a b)) =
      (H ∪ (U.image Sigma.fst ×ˢ (Finset.univ : Finset I))).disjSum
        ((H.image cell).biUnion block) := by
    ext b
    cases b with
    | inl p =>
      simp [Sum.exists,rel,adj]
      aesop
    | inr s =>
      simp [Sum.exists,rel,adj,eligible,cell,block]
      exact ⟨fun ⟨a,b,h⟩ => ⟨b,a,h⟩, fun ⟨b,a,h⟩ => ⟨a,b,h⟩⟩
  -- Each distinct cell contributes once because the two families are disjoint.
  have sizeN (U : Finset (Slots k)) (H : Finset (Fin m × I)) :
      (Finset.univ.filter (fun b => ∃ a ∈ U.disjSum H, rel a b)).card =
      (H ∪ (U.image Sigma.fst ×ˢ (Finset.univ : Finset I))).card +
        ∑ p ∈ H.image cell, (block p).card := by
    rw [splitN,Finset.card_disjSum,Finset.card_biUnion]
    intro p hp q hq hn
    apply Finset.disjoint_left.mpr
    intro s hs ht
    have ps := Finset.mem_inter.mp hs
    have qs := Finset.mem_inter.mp ht
    apply hn
    apply Prod.ext
    · by_contra he
      exact Finset.disjoint_left.mp (hA he) ps.1 qs.1
    · by_contra he
      exact Finset.disjoint_left.mp (hB he) ps.2 qs.2
  rw [route_iff]
  change (∃ f, Injective f ∧ ∀ a, rel a (f a)) ↔ _
  rw [← Fintype.all_card_le_filter_rel_iff_exists_injective]
  constructor
  · intro h U H
    have ht := h (U.disjSum H)
    simpa only [Finset.card_disjSum,sizeN,cell,block] using ht
  · intro h T
    rw [← T.toLeft_disjSum_toRight,Finset.card_disjSum,sizeN]
    exact h _ _

end OMA.TransversalProof

open OMA.TransversalProof OMA.S_mo_472465

theorem OMA.solution : type_of% @OMA.S_mo_472465.main := by
  intro I S _ _ _ _ A B m k hA hB
  rw [packing_iff]
  exact exists_congr (fun π => cuts_iff A B k hA hB π)
