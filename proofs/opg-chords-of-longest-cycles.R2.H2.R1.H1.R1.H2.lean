import OMAReductions.R_opg_chords_of_longest_cycles_R2_H2_R1_H1_R1
import Mathlib

-- Step opg-chords-of-longest-cycles.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction opg-chords-of-longest-cycles.R2.H2.R1.H1.R1
-- Credit: @zepedroc

/- The path-state and port-rotation lemmas (the parity argument for second Hamiltonian
   cycles) are adapted from the merged reduction opg-chords-of-longest-cycles.R5 (submitted
   by Air-crypto), then specialized here to spanning cycles with a prescribed edge and an
   independent set of exceptional vertices, following Li and Liu, arXiv:2406.07942,
   Lemmas 2.2, 2.4 and 2.5. -/

namespace OMA.ChordsCubic

-- The path-state and port-rotation lemmas are adapted from the R5 reduction.
open OMA.S_opg_chords_of_longest_cycles
open Finset

/-- A finite set with a fixed-point-free involution has even cardinality. -/
private theorem even_card_of_pairing {α : Type} [Fintype α] (f : α → α)
    (hinv : Function.Involutive f) (hfixed : ∀ a, f a ≠ a) : Even (Fintype.card α) := by
  classical
  let G : SimpleGraph α := {
    Adj := fun x y => f x = y
    symm := ⟨fun {x y} h => by simpa [← h] using hinv x⟩
    loopless := ⟨hfixed⟩
  }
  have hneigh (a : α) : G.neighborFinset a = {f a} := by
    ext b
    simp [G, eq_comm]
  have hodd : (univ.filter (fun v => Odd (G.degree v))) = univ := by
    apply filter_true_of_mem
    intro a _
    rw [← G.card_neighborFinset_eq_degree, hneigh, card_singleton]
    decide
  simpa [hodd] using G.even_card_odd_degree_vertices

/-- In a finite set partitioned into states with an even number of ports, the unpaired
ports have even cardinality when all remaining ports are paired. -/
private theorem even_unpaired_ports {S : Type} [Fintype S] (P : S → Type)
    [∀ s, Fintype (P s)] (localEven : ∀ s, Even (Fintype.card (P s)))
    (exit : (Σ s, P s) → Prop) [DecidablePred exit]
    (pair : {p : (Σ s, P s) // ¬exit p} → {p : (Σ s, P s) // ¬exit p})
    (hinv : Function.Involutive pair) (hfree : ∀ p, pair p ≠ p) :
    Even (Fintype.card {p : (Σ s, P s) // exit p}) := by
  classical
  have hTotal : Even (Fintype.card (Σ s, P s)) := by
    rw [Fintype.card_sigma]
    exact Finset.even_sum (fun s => Fintype.card (P s)) (fun s _ => localEven s)
  have hPair := even_card_of_pairing pair hinv hfree
  have hSplit :
      Fintype.card {p : (Σ s, P s) // exit p} +
      Fintype.card {p : (Σ s, P s) // ¬exit p} = Fintype.card (Σ s, P s) := by
    simpa using Fintype.card_congr (Equiv.sumCompl exit)
  rw [← hSplit] at hTotal
  exact (Nat.even_add.mp hTotal).mpr hPair

/-- Reversing the initial segment of an end-to-start path is a legal rotation
when the current endpoint is adjacent to the pivot and the pivot is not the start. -/
private theorem rotate_path {V : Type} (G : SimpleGraph V) (front tail : List V) (u z : V)
    (hmem : front.head? = some u) (hadj : G.Adj u z)
    (hpath : List.IsChain G.Adj (front ++ z :: tail))
    (hnodup : (front ++ z :: tail).Nodup) :
    List.IsChain G.Adj (front.reverse ++ z :: tail) ∧
      (front.reverse ++ z :: tail).Nodup ∧
      (front.reverse ++ z :: tail).Perm (front ++ z :: tail) := by
  have he := (List.reverse_perm front).append_right (z :: tail)
  refine ⟨List.isChain_split.mpr ⟨?_, (List.isChain_split.mp hpath).2⟩,
    he.nodup_iff.mpr hnodup, he⟩
  cases front with
  | nil => simp at hmem
  | cons x xs =>
    have hx : x = u := by simpa using hmem
    subst x
    have hf : List.IsChain G.Adj (u :: xs) :=
      ((List.isChain_split.mp hpath).1).left_of_append
    have hr : List.IsChain G.Adj (u :: xs).reverse :=
      List.isChain_reverse.mpr (hf.imp (fun _ _ h => h.symm))
    rw [List.reverse_cons, List.append_assoc]
    change List.IsChain G.Adj (xs.reverse ++ u :: [z])
    exact List.isChain_split.mpr ⟨by simpa using hr, List.isChain_pair.mpr hadj⟩

/-- Choosing the first occurrence of a pivot by its index makes the reverse move
computationally deterministic. -/
private theorem rotation_involutive_at_split {V : Type} [DecidableEq V]
    (u : List V) (z : V) (v : List V) (hz : z ∉ u) :
    let f := fun l : List V => (l.take (l.idxOf z)).reverse ++ l.drop (l.idxOf z)
    f (f (u ++ z :: v)) = u ++ z :: v := by
  dsimp
  have hi : (u ++ z :: v).idxOf z = u.length := by
    rw [List.idxOf_append_of_notMem hz, List.idxOf_cons_self, Nat.add_zero]
  have hr : z ∉ u.reverse := by simpa using hz
  have hj : (u.reverse ++ z :: v).idxOf z = u.reverse.length := by
    rw [List.idxOf_append_of_notMem hr, List.idxOf_cons_self, Nat.add_zero]
  simp [hi, hj]

open Finset

variable {V : Type} [DecidableEq V]

/-- A rooted path is stored backwards, with the first two chosen vertices at
the end, and contains every vertex of the designated set. -/
private def IsState (G : SimpleGraph V) (a b : V) (R : Finset V) (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain G.Adj ∧ (∃ q : List V, p = q ++ [b,a]) ∧
    3 ≤ p.length ∧ ∀ v ∈ R, v ∈ p

private def State (G : SimpleGraph V) (a b : V) (R : Finset V) :=
  {p : List V // IsState G a b R p}

variable {G : SimpleGraph V} {a b : V} {R : Finset V}

private instance [Finite V] : Finite (State G a b R) := by
  classical
  let := Fintype.ofFinite V
  exact Finite.of_injective (fun p : State G a b R => (⟨p.val, p.property.1⟩ : {l : List V // l.Nodup}))
    (fun _ _ h => Subtype.ext (congrArg (fun p : {l : List V // l.Nodup} => p.val) h))

private noncomputable instance [Fintype V] : Fintype (State G a b R) := by
  classical
  exact Fintype.ofFinite (State G a b R)

private theorem two_head_vertices (p : State G a b R) : ∃ u v w q, p.val = u :: v :: w :: q := by
  rcases p with ⟨p, hp⟩
  have hl : 3 ≤ p.length := hp.2.2.2.1
  rcases p with _ | ⟨u, _ | ⟨v, _ | ⟨w,q⟩⟩⟩ <;> simp_all

private def head (p : State G a b R) : V :=
  p.val.head (by have h := p.property.2.2.2.1; intro hn; simp [hn] at h)

private def pred (p : State G a b R) : V :=
  p.val.tail.head (by obtain ⟨u,v,w,q,h⟩ := two_head_vertices p; simp [h])

private theorem head_adj_pred (p : State G a b R) : G.Adj (head p) (pred p) := by
  obtain ⟨u,v,w,q,h⟩ := two_head_vertices p
  have hc := p.property.2.1
  rw [h, List.isChain_cons_cons] at hc
  simpa [head, pred, h] using hc.1

private theorem anchor_not_pred (p : State G a b R) : pred p ≠ a := by
  obtain ⟨u,v,w,q,h⟩ := two_head_vertices p
  obtain ⟨s, hs⟩ := p.property.2.2.1
  have ht : p.val.getLast? = some a := by simp [hs]
  suffices hne : v ≠ a by simpa [pred,h] using hne
  have hn := p.property.1
  rw [h] at ht hn
  simp only [List.getLast?_cons_cons] at ht
  have hm : a ∈ w :: q := List.mem_of_mem_getLast? (by rw [ht]; simp)
  have hv : v ∉ w :: q := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
  intro e
  exact hv (e.symm ▸ hm)

private theorem heads_not_anchor (p : State G a b R) : head p ≠ a ∧ head p ≠ b := by
  obtain ⟨s, hs⟩ := p.property.2.2.1
  have hn := p.property.1
  have hl := p.property.2.2.2.1
  rw [hs] at hn hl
  have hsne : s ≠ [] := by intro h; simp [h] at hl
  rcases s with _ | ⟨u, us⟩
  · cases hsne rfl
  have hnot : u ∉ us ++ [b,a] := (List.nodup_cons.mp hn).1
  constructor
  · intro h
    apply hnot
    have e : head p = u := by simp [head, hs]
    rw [e] at h
    simp [h]
  · intro h
    apply hnot
    have e : head p = u := by simp [head, hs]
    rw [e] at h
    simp [h]

/-- Ordinary ports choose an incident forward edge different from the predecessor.
There is also a single deletion port if the endpoint is not required. -/
private def Port (p : State G a b R) :=
  { w : V // G.Adj (head p) w ∧ w ≠ pred p } ⊕ { u : Unit // head p ∉ R }

private instance [Fintype V] [DecidableRel G.Adj] (p : State G a b R) : Fintype (Port p) := by
  unfold Port
  infer_instance

private theorem port_card_even [Fintype V] [DecidableRel G.Adj]
    (parity : ∀ p : State G a b R, (Odd (G.degree (head p)) ↔ head p ∈ R))
    (p : State G a b R) : Even (Fintype.card (Port p)) := by
  have hpred := head_adj_pred p
  have hpar := parity p
  let S := (G.neighborFinset (head p)).erase (pred p)
  let e : { w : V // G.Adj (head p) w ∧ w ≠ pred p } ≃ ↥S :=
    Equiv.subtypeEquivRight fun w => by simp [S, and_comm]
  have h1 : Fintype.card { w : V // G.Adj (head p) w ∧ w ≠ pred p } =
      G.degree (head p) - 1 := by
    rw [Fintype.card_congr e, Fintype.card_coe, card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hpred),
      G.card_neighborFinset_eq_degree]
  have hpos : 1 ≤ G.degree (head p) := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨pred p, (G.mem_neighborFinset _ _).mpr hpred⟩
  unfold Port
  rw [Fintype.card_sum, h1]
  by_cases hr : head p ∈ R
  · have h0 : Fintype.card { u : Unit // head p ∉ R } = 0 := by
      letI : IsEmpty { u : Unit // head p ∉ R } := ⟨fun x => x.property hr⟩
      exact Fintype.card_eq_zero
    rw [h0, Nat.add_zero]
    obtain ⟨k,hk⟩ := hpar.mpr hr
    exact ⟨k, by omega⟩
  · have hU : Fintype.card { u : Unit // head p ∉ R } = 1 := by
      let E : { u : Unit // head p ∉ R } ≃ Unit :=
        ⟨Subtype.val, fun _ => ⟨(),hr⟩, fun _ => Subtype.ext (Subsingleton.elim _ _),
          fun _ => Subsingleton.elim _ _⟩
      simp [Fintype.card_congr E]
    rw [hU, Nat.sub_add_cancel hpos]
    exact Nat.not_odd_iff_even.mp (fun h => hr (hpar.mp h))

private theorem head_eq_of_cons (p : State G a b R) {x : V} {xs : List V}
    (h : p.val = x :: xs) : head p = x := by simp [head, h]

private theorem pred_eq_of_cons_cons (p : State G a b R) {x y : V} {xs : List V}
    (h : p.val = x :: y :: xs) : pred p = y := by simp [pred, h]

private theorem head_not_mem_tail (p : State G a b R) :
    head p ∉ p.val.tail := by
  obtain ⟨u,v,w,q,h⟩ := two_head_vertices p
  rw [head_eq_of_cons p h, h]
  have hn := p.property.1
  rw [h] at hn
  exact (List.nodup_cons.mp hn).1

private theorem anchor_in_state (p : State G a b R) : a ∈ p.val := by
  obtain ⟨q,hq⟩ := p.property.2.2.1
  simp [hq]

private theorem extend_state (p : State G a b R) (v : V)
    (hv : v ∉ p.val) (ha : G.Adj (head p) v) : IsState G a b R (v :: p.val) := by
  obtain ⟨u,w,x,l,he⟩ := two_head_vertices p
  obtain ⟨q,hq⟩ := p.property.2.2.1
  refine ⟨List.nodup_cons.mpr ⟨hv,p.property.1⟩, ?_,
    ⟨v :: q, by simp [hq]⟩, ?_, fun z hz => List.mem_cons_of_mem _ (p.property.2.2.2.2 _ hz)⟩
  · have hc := p.property.2.1
    have hp : G.Adj v u := by simpa [head,he] using ha.symm
    simpa [he, List.isChain_cons_cons] using And.intro hp (show (u :: w :: x :: l).IsChain G.Adj by rwa [he] at hc)
  · have h := p.property.2.2.2.1
    simp only [List.length_cons]
    omega

private theorem delete_state (hR : 3 ≤ R.card) (p : State G a b R)
    (hr : head p ∉ R) : IsState G a b R p.val.tail := by
  classical
  obtain ⟨u,v,w,q,h⟩ := two_head_vertices p
  obtain ⟨s,hs⟩ := p.property.2.2.1
  have hsn : s ≠ [] := by
    intro hnil
    have hl := p.property.2.2.2.1
    simp [hs, hnil] at hl
  have hRmem : ∀ x ∈ R, x ∈ p.val.tail := by
    intro x hx
    have hm := p.property.2.2.2.2 x hx
    rw [h] at hm ⊢
    rcases List.mem_cons.mp hm with he | he
    · exact (hr ((head_eq_of_cons p h).trans he.symm ▸ hx)).elim
    · exact he
  have hlen : 3 ≤ p.val.tail.length := hR.trans
    ((card_le_card (show R ⊆ p.val.tail.toFinset from
       fun x hx => List.mem_toFinset.mpr (hRmem x hx))).trans (List.toFinset_card_le _))
  refine ⟨p.property.1.tail, p.property.2.1.tail, ?_, hlen, hRmem⟩
  cases s with
  | nil => contradiction
  | cons x xs => exact ⟨xs, by simp [hs]⟩

/-- A rotation at a pivot other than the first prescribed vertex preserves the root edge. -/
private theorem rotate_state_of_split (p : State G a b R) (front back : List V) (z : V)
    (hsplit : p.val = front ++ z :: back) (hne : front ≠ [])
    (hza : z ≠ a) (hAdj : G.Adj (head p) z) :
    IsState G a b R (front.reverse ++ z :: back) := by
  have hfront : front.head? = some (head p) := by
    cases front with
    | nil => contradiction
    | cons u us => simp [head,hsplit]
  obtain ⟨hchain, hn, he⟩ := rotate_path G front back (head p) z hfront hAdj
    (hsplit ▸ p.property.2.1) (hsplit ▸ p.property.1)
  have hstate : (front.reverse ++ z :: back).length = p.val.length :=
    he.length_eq.trans (congrArg List.length hsplit).symm
  have hRmem (x : V) (hx : x ∈ R) : x ∈ front.reverse ++ z :: back :=
    he.mem_iff.mpr (hsplit ▸ p.property.2.2.2.2 _ hx)
  refine ⟨hn, hchain, ?_, hstate.symm ▸ p.property.2.2.2.1, hRmem⟩
  obtain ⟨q,hq⟩ := p.property.2.2.1
  have hpivot : z ∈ q ++ [b,a] := by rw [← hq, hsplit]; simp
  rcases List.mem_append.mp hpivot with hqz | hab
  · obtain ⟨l₁,l₂,hq'⟩ := List.mem_iff_append.mp hqz
    have hfront' : z ∉ front := by
      intro h
      have hn' := p.property.1
      rw [hsplit] at hn'
      exact (hn'.disjoint h (by simp) : False)
    have h₁ : p.val.idxOf z = front.length := by
      rw [hsplit, List.idxOf_append_of_notMem hfront', List.idxOf_cons_self, Nat.add_zero]
    have hl : z ∉ l₁ := by
      intro h
      have hn' := p.property.1
      rw [hq,hq',List.append_assoc] at hn'
      exact (hn'.disjoint h (by simp) : False)
    have h₂ : p.val.idxOf z = l₁.length := by
      rw [hq,hq',List.append_assoc, List.idxOf_append_of_notMem hl]
      simp
    have heq : front.length = l₁.length := h₁.symm.trans h₂
    have htail : z :: back = (z :: l₂) ++ [b,a] := by
      have h₃ := congrArg (fun t : List V => t.drop front.length) (hsplit.symm.trans hq)
      rw [hq', List.append_assoc, heq] at h₃
      simpa [heq] using h₃
    exact ⟨front.reverse ++ z :: l₂, by rw [htail,← List.append_assoc]⟩
  · have hb : z = b := by simpa [hza] using hab
    subst z
    have hz : b ∉ front := by
      intro h
      have hnp := p.property.1
      rw [hsplit] at hnp
      exact (hnp.disjoint h (by simp) : False)
    have hzq : b ∉ q := by
      intro h
      exact ((hq ▸ p.property.1).disjoint h (by simp) : False)
    have hlen : front.length = q.length := by
      have h₁ : p.val.idxOf b = front.length := by
        rw [hsplit,List.idxOf_append_of_notMem hz,List.idxOf_cons_self,Nat.add_zero]
      have h₂ : p.val.idxOf b = q.length := by
        rw [hq,List.idxOf_append_of_notMem hzq,List.idxOf_cons_self,Nat.add_zero]
      exact h₁.symm.trans h₂
    have ht := congrArg (fun t : List V => t.drop front.length) (hsplit.symm.trans hq)
    have hbck : b :: back = [b,a] := by simpa [hlen] using ht
    exact ⟨front.reverse, congrArg (fun l => front.reverse ++ l) hbck⟩

private def rotating (z : V) (l : List V) : List V :=
  (l.take (l.idxOf z)).reverse ++ l.drop (l.idxOf z)

private theorem rotate_partner (p : State G a b R) (z : V)
    (hz : z ∈ p.val) (hza : z ≠ a) (hzp : z ≠ pred p) (ha : G.Adj (head p) z) :
    ∃ q : State G a b R, q.val = rotating z p.val ∧ G.Adj (head q) z ∧
      z ≠ pred q ∧ z ∈ q.val ∧ q ≠ p ∧ rotating z q.val = p.val := by
  obtain ⟨f,s,hs⟩ := List.mem_iff_append.mp hz
  have hf : 2 ≤ f.length := by
    rcases f with _ | ⟨u, _ | ⟨v,fs⟩⟩
    · have hhead : head p = z := by simp [head,hs]
      exact False.elim (G.loopless.irrefl z (hhead ▸ ha))
    · have hpred : pred p = z := by simp [pred,hs]
      exact False.elim (hzp hpred.symm)
    · simp
  have hzmem : z ∉ f := by
    intro h
    exact ((hs ▸ p.property.1).disjoint h (by simp) : False)
  have hrot : rotating z p.val = f.reverse ++ z :: s := by
    rw [rotating,hs,List.idxOf_append_of_notMem hzmem,List.idxOf_cons_self,Nat.add_zero]
    simp
  let q : State G a b R := ⟨_, rotate_state_of_split p f s z hs (by intro hn; simp [hn] at hf) hza ha⟩
  have hq : q.val = f.reverse ++ z :: s := rfl
  have hzmem' : z ∉ f.reverse := by simpa using hzmem
  have hrl : 2 ≤ f.reverse.length := by simpa using hf
  obtain ⟨y,v,tl,hrev⟩ : ∃ y v tl, f.reverse = y :: v :: tl := by
    generalize he : f.reverse = l at hrl
    rcases l with _ | ⟨y, _ | ⟨v,tl⟩⟩ <;> simp_all
  have hq' : q.val = y :: v :: (tl ++ z :: s) := by simp [hq,hrev]
  have hqhand : G.Adj (head q) z := by
    have hp := p.property.2.1
    rw [hs] at hp
    have hchain : (f ++ [z]).reverse.IsChain G.Adj :=
      List.isChain_reverse.mpr ((List.isChain_split.mp hp).1.imp (fun _ _ h => h.symm))
    rw [List.reverse_append,hrev] at hchain
    have hr : G.Adj z y := (List.isChain_cons_cons.mp hchain).1
    rw [head_eq_of_cons q hq']
    exact hr.symm
  have hqpred : z ≠ pred q := by
    rw [pred_eq_of_cons_cons q hq']
    intro he
    exact hzmem' (by simp [hrev, he])
  have hneq : q ≠ p := by
    intro he
    have len := hf
    rcases f with _ | ⟨u,us⟩
    · simp at len
    have hphead : head p = u := by simp [head,hs]
    have hqhead : head q = u := he ▸ hphead
    have htail := head_not_mem_tail q
    rw [hqhead] at htail
    apply htail
    have hspos : 0 < us.reverse.length := by simp at len ⊢; omega
    have hrev' : q.val = us.reverse ++ u :: z :: s := by simp [hq,List.reverse_cons]
    rw [hrev']
    generalize h' : us.reverse = t at hspos ⊢
    cases t with
    | nil => simp at hspos
    | cons k ks => simp
  refine ⟨q,hrot.symm,hqhand,hqpred,by simp [hq],hneq,?_⟩
  have hi : rotating z (rotating z (f ++ z :: s)) = f ++ z :: s := rotation_involutive_at_split f z s hzmem
  have hfirst : rotating z (f ++ z :: s) = q.val := by rw [← hs]; exact hrot.trans hq.symm
  exact (congrArg (rotating z) hfirst.symm).trans (hi.trans hs.symm)

private def Port.key {p : State G a b R} (k : Port p) : Option V :=
  Sum.elim (fun w => some w.val) (fun _ => none) k

private theorem Port.key_injective {p : State G a b R} : Function.Injective (Port.key (p := p)) := by
  intro u v h
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      exact congrArg Sum.inl (Subtype.ext (Option.some.inj h))
    | inr v => cases h
  | inr u =>
    cases v with
    | inl v => cases h
    | inr v => exact congrArg Sum.inr (Subtype.ext (Subsingleton.elim _ _))

private abbrev TotalPort (G : SimpleGraph V) (a b : V) (R : Finset V) :=
  Σ p : State G a b R, Port p

private def IsExit (q : TotalPort G a b R) : Prop := q.2.key = some a

private abbrev FreePort (G : SimpleGraph V) (a b : V) (R : Finset V) :=
  {q : TotalPort G a b R // ¬IsExit q}

private def state (p : FreePort G a b R) : State G a b R := p.val.1
private def key (p : FreePort G a b R) : Option V := p.val.2.key

private theorem totalPort_ext {u v : TotalPort G a b R} (h : u.1 = v.1)
    (hk : u.2.key = v.2.key) : u = v := by
  rcases u with ⟨p,k⟩
  rcases v with ⟨q,l⟩
  dsimp at h
  subst q
  exact congrArg (Sigma.mk p) (Port.key_injective hk)

private theorem freePort_ext {u v : FreePort G a b R} (h : (state u).val = (state v).val)
    (hk : key u = key v) : u = v :=
  Subtype.ext (totalPort_ext (Subtype.ext h) hk)

private def endpointPort (p : State G a b R) (v : V) (ha : G.Adj (head p) v)
    (hp : v ≠ pred p) (hroot : v ≠ a) : FreePort G a b R :=
  ⟨⟨p, .inl ⟨v,ha,hp⟩⟩, fun h => hroot (Option.some.inj h)⟩

private def deletionPort (p : State G a b R) (hr : head p ∉ R) : FreePort G a b R :=
  ⟨⟨p, .inr ⟨(),hr⟩⟩, fun h => by change (none : Option V) = some a at h; cases h⟩

/-- The ports for a deletion and the reverse extension are paired. -/
private def DeletePair (u v : FreePort G a b R) : Prop :=
  key u = none ∧ key v = some (head (state u)) ∧
    (state u).val = head (state u) :: (state v).val

/-- The ports for the two orientations of the same path rotation are paired. -/
private def RotationPair (u v : FreePort G a b R) : Prop :=
  ∃ z : V, key u = some z ∧ key v = some z ∧ z ∈ (state u).val ∧ z ∈ (state v).val ∧
    (state v).val = rotating z (state u).val ∧ (state u).val = rotating z (state v).val ∧
    state u ≠ state v

private def PortPair (u v : FreePort G a b R) : Prop :=
  DeletePair u v ∨ DeletePair v u ∨ RotationPair u v

private theorem portPair_symm {u v : FreePort G a b R} (h : PortPair u v) : PortPair v u := by
  rcases h with h | h | ⟨z,hk,hl,hm,hn,hr,hs,hd⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨z,hl,hk,hn,hm,hs,hr,hd.symm⟩)

private theorem portPair_ne {u v : FreePort G a b R} (h : PortPair u v) : u ≠ v := by
  intro eq
  subst v
  rcases h with ⟨hk,hl,_⟩ | ⟨hk,hl,_⟩ | ⟨_,_,_,_,_,_,_,hn⟩
  · rw [hk] at hl
    cases hl
  · rw [hk] at hl
    cases hl
  · exact hn rfl

private theorem delete_pair_key_absent {u v : FreePort G a b R} {z : V}
    (h : DeletePair v u) (hz : key u = some z) : z ∉ (state u).val := by
  have he := Option.some.inj (h.2.1.symm.trans hz)
  have hn := (state v).property.1
  rw [h.2.2,he] at hn
  exact (List.nodup_cons.mp hn).1

private theorem portPair_unique {u v w : FreePort G a b R} (hv : PortPair u v)
    (hw : PortPair u w) : v = w := by
  rcases hv with dv | ev | ⟨z,hzu,hzv,hzm,_,hv,_,_⟩
  · rcases hw with dw | ew | ⟨t,ht,_,_,_,_,_,_⟩
    · exact freePort_ext (List.cons.inj (dv.2.2.symm.trans dw.2.2)).2
        (dv.2.1.trans dw.2.1.symm)
    · cases dv.1.symm.trans ew.2.1
    · cases dv.1.symm.trans ht
  · rcases hw with dw | ew | ⟨t,ht,_,htm,_,_,_,_⟩
    · cases dw.1.symm.trans ev.2.1
    · have he := Option.some.inj (ev.2.1.symm.trans ew.2.1)
      exact freePort_ext (ev.2.2.trans (by rw [he]; exact ew.2.2.symm)) (ev.1.trans ew.1.symm)
    · exact (delete_pair_key_absent ev ht htm).elim
  · rcases hw with dw | ew | ⟨t,ht,htw,_,_,hw,_,_⟩
    · cases dw.1.symm.trans hzu
    · exact (delete_pair_key_absent ew hzu hzm).elim
    · have he := Option.some.inj (hzu.symm.trans ht)
      exact freePort_ext (hv.trans (by rw [he]; exact hw.symm)) (hzv.trans (by rw [he]; exact htw.symm))

private theorem pred_mem_state (p : State G a b R) : pred p ∈ p.val := by
  obtain ⟨u,v,w,q,h⟩ := two_head_vertices p
  rw [pred_eq_of_cons_cons p h, h]
  simp

private theorem portPair_exists (hR : 3 ≤ R.card) (u : FreePort G a b R) :
    ∃ v, PortPair u v := by
  rcases u with ⟨⟨p, pport⟩, hport⟩
  cases pport with
  | inr deletion =>
    let q : State G a b R := ⟨_,delete_state hR p deletion.property⟩
    obtain ⟨x,y,z,l,hp⟩ := two_head_vertices p
    have hq : q.val = y :: z :: l := by simp [q,hp]
    have hpx := head_eq_of_cons p hp
    have hpy := pred_eq_of_cons_cons p hp
    have hadj : G.Adj (head q) (head p) := by
      rw [head_eq_of_cons q hq, hpx]
      simpa [hpx,hpy] using (head_adj_pred p).symm
    have hnp : head p ∉ q.val := head_not_mem_tail p
    have hpred : head p ≠ pred q := fun h => hnp (h.symm ▸ pred_mem_state q)
    let v := endpointPort q (head p) hadj hpred (heads_not_anchor p).1
    exact ⟨v,Or.inl ⟨rfl,rfl,by change p.val = head p :: q.val; rw [hp,hpx,hq]⟩⟩
  | inl slot =>
    have hz := slot.property
    have hza : slot.val ≠ a := fun h => hport (congrArg some h)
    by_cases hm : slot.val ∈ p.val
    · obtain ⟨q,hq,hadj,hp,hmq,hne,hi⟩ :=
        rotate_partner p slot.val hm hza hz.2 hz.1
      let v := endpointPort q slot.val hadj hp hza
      exact ⟨v,Or.inr (Or.inr ⟨slot.val,rfl,rfl,hm,hmq,hq,hi.symm,hne.symm⟩)⟩
    · let q : State G a b R := ⟨_,extend_state p slot.val hm hz.1⟩
      have hq : q.val = slot.val :: p.val := rfl
      have hqr : head q ∉ R := by
        rw [head_eq_of_cons q hq]
        exact fun h => hm (p.property.2.2.2.2 _ h)
      let v := deletionPort q hqr
      exact ⟨v,Or.inr (Or.inl ⟨rfl,by change some slot.val = some (head q); rw [head_eq_of_cons q hq],
        by change q.val = head q :: p.val; rw [hq,head_eq_of_cons q hq]⟩)⟩

/-- If all non-anchor vertices have odd degree precisely when required, any
closing rooted path through the required set has a different closing partner. -/
private theorem exists_second_closure [Fintype V] [DecidableRel G.Adj]
    (hR : 3 ≤ R.card)
    (parity : ∀ p : State G a b R, (Odd (G.degree (head p)) ↔ head p ∈ R))
    (p : State G a b R) (hclose : G.Adj (head p) a) :
    ∃ q : State G a b R, q ≠ p ∧ G.Adj (head q) a := by
  classical
  let pair : FreePort G a b R → FreePort G a b R := fun u =>
    Classical.choose (portPair_exists hR u)
  have hpair (u : FreePort G a b R) : PortPair u (pair u) :=
    Classical.choose_spec (portPair_exists hR u)
  have hi : Function.Involutive pair := fun u =>
    portPair_unique (hpair (pair u)) (portPair_symm (hpair u))
  have hf (u : FreePort G a b R) : pair u ≠ u := (portPair_ne (hpair u)).symm
  have hEven : Even (Fintype.card {u : TotalPort G a b R // IsExit u}) :=
    even_unpaired_ports Port (port_card_even parity) IsExit pair hi hf
  by_contra! h
  let first : {u : TotalPort G a b R // IsExit u} :=
    ⟨⟨p, .inl ⟨a,hclose,(anchor_not_pred p).symm⟩⟩,rfl⟩
  have heq (u : {u : TotalPort G a b R // IsExit u}) : u = first := by
    have he : u.val.2.key = some a := u.property
    have ha : G.Adj (head u.val.1) a := by
      rcases u with ⟨⟨t,k⟩, hk⟩
      cases k with
      | inl c =>
        have eq : c.val = a := Option.some.inj hk
        simpa only [eq] using c.property.1
      | inr c => cases hk
    have hstate : u.val.1 = p := Classical.byContradiction fun hn => h u.val.1 hn ha
    exact Subtype.ext (totalPort_ext hstate he)
  let e : {u : TotalPort G a b R // IsExit u} ≃ Unit :=
    ⟨fun _ => (), fun _ => first, fun u => (heq u).symm, fun _ => Subsingleton.elim _ _⟩
  rw [Fintype.card_congr e] at hEven
  simp at hEven

/-- At most two neighbors in the selected vertex set force a path with prescribed
first edge and length to have a unique vertex sequence. -/
private theorem anchored_chains_unique
    (deg : ∀ c ∈ R, ∀ x y z : V, x ∈ R → y ∈ R → z ∈ R →
      G.Adj c x → G.Adj c y → G.Adj c z → x ≠ y → x ≠ z → y = z)
    (x y : V) (xs ys : List V)
    (hxs : (x :: y :: xs).IsChain G.Adj) (hys : (x :: y :: ys).IsChain G.Adj)
    (hnx : (x :: y :: xs).Nodup) (hny : (x :: y :: ys).Nodup)
    (hrx : ∀ v ∈ x :: y :: xs, v ∈ R) (hry : ∀ v ∈ x :: y :: ys, v ∈ R)
    (hlen : xs.length = ys.length) : xs = ys := by
  induction xs generalizing x y ys with
  | nil => simpa using (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons u us ih =>
    cases ys with
    | nil => simp at hlen
    | cons v vs =>
      have hxy : G.Adj y x := hxs.rel.symm
      have hyu : G.Adj y u := hxs.of_cons.rel
      have hyv : G.Adj y v := hys.of_cons.rel
      have hxu : x ≠ u := fun h => (List.nodup_cons.mp hnx).1 (by rw [h]; simp)
      have hxv : x ≠ v := fun h => (List.nodup_cons.mp hny).1 (by rw [h]; simp)
      obtain rfl : u = v := deg y (hrx _ (by simp)) x u v (hrx _ (by simp)) (hrx _ (by simp))
        (hry _ (by simp)) hxy hyu hyv hxu hxv
      congr 1
      exact ih y u vs hxs.of_cons hys.of_cons hnx.tail hny.tail
        (fun w hw => hrx w (List.mem_cons_of_mem _ hw))
        (fun w hw => hry w (List.mem_cons_of_mem _ hw))
        (Nat.succ.inj hlen)

private theorem state_unique_on_support
    (deg : ∀ c ∈ R, ∀ x y z : V, x ∈ R → y ∈ R → z ∈ R →
      G.Adj c x → G.Adj c y → G.Adj c z → x ≠ y → x ≠ z → y = z)
    (p q : State G a b R)
    (hp : ∀ v ∈ p.val, v ∈ R) (hq : ∀ v ∈ q.val, v ∈ R) : q = p := by
  have hsize (t : State G a b R) (ht : ∀ v ∈ t.val, v ∈ R) :
      t.val.length = R.card := by
    have he : t.val.toFinset = R := by
      ext x
      exact ⟨fun hm => ht x (List.mem_toFinset.mp hm),
        fun hm => List.mem_toFinset.mpr (t.property.2.2.2.2 x hm)⟩
    exact (List.toFinset_card_of_nodup t.property.1).symm.trans (congrArg Finset.card he)
  obtain ⟨sp,hsp⟩ := p.property.2.2.1
  obtain ⟨sq,hsq⟩ := q.property.2.2.1
  have hlen : sp.reverse.length = sq.reverse.length := by
    have he := (hsize p hp).trans (hsize q hq).symm
    rw [hsp,hsq] at he
    simp at he ⊢
    exact he
  have hrev (t : State G a b R) (s : List V) (ht : t.val = s ++ [b,a]) :
      t.val.reverse = a :: b :: s.reverse := by simp [ht]
  have hn (t : State G a b R) : t.val.reverse.Nodup := List.nodup_reverse.mpr t.property.1
  have hc (t : State G a b R) : t.val.reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (t.property.2.1.imp (fun _ _ h => h.symm))
  have hr (t : State G a b R) (ht : ∀ v ∈ t.val, v ∈ R) : ∀ v ∈ t.val.reverse, v ∈ R :=
    fun v hv => ht v (List.mem_reverse.mp hv)
  have he := anchored_chains_unique deg a b sp.reverse sq.reverse
    (hrev p sp hsp ▸ hc p) (hrev q sq hsq ▸ hc q)
    (hrev p sp hsp ▸ hn p) (hrev q sq hsq ▸ hn q)
    (hrev p sp hsp ▸ hr p hp) (hrev q sq hsq ▸ hr q hq) hlen
  apply Subtype.ext
  apply List.reverse_injective
  rw [hrev p sp hsp, hrev q sq hsq, he]

/-- A closed anchored state gives a graph cycle whose length is its path-list size. -/
private theorem cycle_of_closure (p : State G a b R) (hclose : G.Adj (head p) a) :
    ∃ c : G.Walk a a, c.IsCycle ∧ c.length = p.val.length ∧ c.support = a :: p.val := by
  obtain ⟨u,v,w,l,hp⟩ := two_head_vertices p
  obtain ⟨q,hq⟩ := p.property.2.2.1
  let L := a :: p.val
  have hL : L.IsChain G.Adj := by
    change (a :: p.val).IsChain G.Adj
    rw [hp, List.isChain_cons_cons]
    exact ⟨by simpa [head,hp] using hclose.symm, hp ▸ p.property.2.1⟩
  let hne : L ≠ [] := by exact List.cons_ne_nil _ _
  let c := SimpleGraph.Walk.ofSupport L hne hL
  have hend : L.getLast hne = a := by simp [L,hq]
  let c' : G.Walk a a := c.copy rfl hend
  have hcL : c'.support = L := (c.support_copy rfl hend).trans
    (SimpleGraph.Walk.support_ofSupport hne hL)
  have hlen : c'.length = p.val.length := by
    rw [show c'.length = c.length from c.length_copy rfl hend]
    simpa [L] using (SimpleGraph.Walk.length_ofSupport hne hL)
  refine ⟨c',?_,hlen,hcL⟩
  apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_,by simpa only [hlen] using p.property.2.2.2.1⟩
  have hnotnil : ¬c'.Nil := by
    intro h
    have h0 := h.length_eq_zero
    have h3 := p.property.2.2.2.1
    omega
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil c' hnotnil, hcL]
  exact p.property.1

open SimpleGraph

private theorem state_from_cycle {V : Type} [DecidableEq V] {G : SimpleGraph V} (a : V)
    (w : G.Walk a a) (hw : w.IsCycle) :
    ∃ p : State G a w.snd w.support.toFinset,
      G.Adj (head p) a ∧ (∀ v ∈ p.val, v ∈ w.support.toFinset) ∧
      w.support.toFinset.card = w.length ∧ p.val = w.reverse.support.tail := by
  have hn : ¬w.Nil := by
    intro h
    have hz := h.length_eq_zero
    have h3 := hw.three_le_length
    omega
  let t := w.reverse.support.tail
  have hwR : w.reverse.IsCycle := Walk.isCycle_reverse.mpr hw
  have htN : t.Nodup := hwR.support_nodup
  have htC : t.IsChain G.Adj := w.reverse.isChain_adj_support.tail
  have hlen : t.length = w.length := by
    simp [t,Walk.length_support]
  have hset : t.toFinset = w.support.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    have hmem : x ∈ w.reverse.support ↔ x ∈ w.support := by simp
    rw [← hmem, ← w.reverse.cons_tail_support]
    constructor
    · exact List.mem_cons_of_mem _
    · intro hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact w.reverse.end_mem_tail_support (by simpa using hn)
      · exact hm
  have hs : ∃ s : List V, w.support = a :: w.snd :: s := by
    cases w with
    | nil => exact False.elim (hn (by simp))
    | cons h p =>
      refine ⟨p.support.tail,?_⟩
      rw [Walk.support_cons, Walk.snd_cons]
      exact congrArg (List.cons a) p.cons_tail_support.symm
  obtain ⟨s,hs⟩ := hs
  have hsuf : ∃ q : List V, t = q ++ [w.snd,a] := by
    have hrev : w.reverse.support = s.reverse ++ [w.snd,a] := by simp [Walk.support_reverse,hs]
    have he : a :: t = s.reverse ++ [w.snd,a] := w.reverse.cons_tail_support.trans hrev
    have hsn : s.reverse ≠ [] := by
      intro hn'
      have h1 := congrArg List.length he
      simp [hn'] at h1
      have h3 := hw.three_le_length
      omega
    cases hspec : s.reverse with
    | nil => exact False.elim (hsn hspec)
    | cons x xs =>
      refine ⟨xs,?_⟩
      rw [hspec] at he
      exact (List.cons.inj he).2
  let p : State G a w.snd w.support.toFinset :=
    ⟨t,htN,htC,hsuf,hlen.symm ▸ hw.three_le_length,fun v hv =>
      List.mem_toFinset.mp (hset.symm ▸ hv)⟩
  have hc : G.Adj (head p) a := by
    have he : w.reverse.support = a :: t := w.reverse.cons_tail_support.symm
    have hh := w.reverse.isChain_adj_support
    obtain ⟨u,v,z,l,h⟩ := two_head_vertices p
    have ht : t = u :: v :: z :: l := h
    rw [he,ht,List.isChain_cons_cons] at hh
    rw [head_eq_of_cons p h]
    exact hh.1.symm
  have hcard : w.support.toFinset.card = w.length := by
    exact (congrArg Finset.card hset).symm.trans ((List.toFinset_card_of_nodup htN).trans hlen)
  exact ⟨p,hc,fun v hv => hset ▸ List.mem_toFinset.mpr hv,hcard,rfl⟩

private theorem walk_of_state (p : State G a b R) :
    ∃ w : G.Walk a (head p), w.IsPath ∧ w.support = p.val.reverse ∧
      w.length + 1 = p.val.length := by
  obtain ⟨xs, hxs⟩ := p.property.2.2.1
  have hn : p.val ≠ [] := by simp [hxs]
  let w := Walk.ofSupport p.val hn p.property.2.1
  have he : p.val.getLast hn = a := by
    rw [List.getLast_eq_iff_getLast?_eq_some]
    simp [hxs]
  let w' : G.Walk (head p) a := w.copy rfl he
  have hs : w'.support = p.val :=
    (w.support_copy rfl he).trans (Walk.support_ofSupport hn p.property.2.1)
  have hp : w'.IsPath := by simpa [Walk.isPath_def, hs] using p.property.1
  refine ⟨w'.reverse, hp.reverse, by simp [Walk.support_reverse, hs], ?_⟩
  simpa [Walk.support_reverse, hs] using (Walk.length_support w'.reverse).symm

private theorem state_head_mem (p : State G a b R) : head p ∈ p.val :=
  List.head_mem (by intro h; have hl := p.property.2.2.2.1; simp [h] at hl)

private theorem state_support_as_finset (p : State G a b R)
    (hG : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ R ∧ y ∈ R) :
    p.val.toFinset = R := by
  ext x
  refine ⟨fun hx => ?_, fun hx => List.mem_toFinset.mpr (p.property.2.2.2.2 x hx)⟩
  obtain ⟨w, _, hs, hl⟩ := walk_of_state p
  have hW : 0 < w.length := by
    have h := p.property.2.2.2.1
    omega
  have hm : x ∈ w.support := by simp [hs, List.mem_toFinset.mp hx]
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hm
  by_cases hlt : i < w.length
  · exact (hG (w.toSubgraph.adj_sub (w.toSubgraph_adj_getVert hlt))).1
  · have he : i - 1 + 1 = i := by omega
    have hh := w.toSubgraph_adj_getVert (show i - 1 < w.length by omega)
    rw [he] at hh
    exact (hG (w.toSubgraph.adj_sub hh)).2

open Finset SimpleGraph

end OMA.ChordsCubic

namespace OMA.ChordsCut

open SimpleGraph Finset

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

private def offSet (B : Finset V) (e : Sym2 V) : Prop := Disjoint B e.toFinset

private instance (B : Finset V) : DecidablePred (offSet B) := fun _ => inferInstanceAs (Decidable (Disjoint _ _))

private theorem offSet_pair (B : Finset V) (x y : V) :
    offSet B s(x, y) ↔ x ∉ B ∧ y ∉ B := by
  unfold offSet
  rw [Finset.disjoint_left]
  constructor
  · intro h
    exact ⟨fun hx => h hx (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)),
      fun hy => h hy (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))⟩
  · rintro ⟨hx, hy⟩ v hv he
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp he) with rfl | rfl
    · exact hx hv
    · exact hy hv

private def keepEdges (B : Finset V) {a b : V} (w : G.Walk a b) : Finset (Sym2 V) :=
  w.edges.toFinset.filter (offSet B)

private theorem filtered_card {α : Type} [DecidableEq α] (l : List α) (h : l.Nodup)
    (p : α → Prop) [DecidablePred p] :
    (l.toFinset.filter p).card = (l.filter p).length := by
  rw [List.filter_toFinset, List.toFinset_card_of_nodup (h.filter _)]

/-- Every visit to an independent set uses two incident edges, except at an endpoint. -/
private theorem count_edges {a b : V} (w : G.Walk a b) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) :
    (w.edges.filter (offSet B)).length + 2 * (w.support.filter (· ∈ B)).length =
      w.length + (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) := by
  induction w with
  | @nil x => by_cases h : x ∈ B <;> simp [h]
  | @cons x y z hxy p ih =>
    have hs : offSet B s(x, y) ↔ x ∉ B ∧ y ∉ B := offSet_pair B x y
    by_cases hx : x ∈ B
    · have hy := hi hxy hx
      simp [Walk.edges_cons, Walk.support_cons, hs, hx, hy] at ih ⊢
      omega
    · by_cases hy : y ∈ B <;>
        simp [Walk.edges_cons, Walk.support_cons, hs, hx, hy] at ih ⊢ <;> omega

private theorem count_path {a b : V} {w : G.Walk a b} (hw : w.IsPath) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) :
    (keepEdges B w).card + 2 * (w.support.toFinset ∩ B).card =
      w.length + (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) := by
  have he : w.support.toFinset ∩ B = w.support.toFinset.filter (· ∈ B) := by ext; simp
  rw [keepEdges, filtered_card _ hw.isTrail.edges_nodup, he,
    filtered_card _ hw.support_nodup]
  exact count_edges w B hi

private theorem count_cycle {a : V} {w : G.Walk a a} (hw : w.IsCycle) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) :
    (keepEdges B w).card + 2 * (w.support.toFinset ∩ B).card = w.length := by
  have he : w.support.toFinset = w.support.tail.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    rw [← w.cons_tail_support, List.mem_cons]
    exact ⟨fun h => h.elim (fun h => h ▸ w.end_mem_tail_support hw.not_nil) id, Or.inr⟩
  have he' : w.support.tail.toFinset ∩ B = w.support.tail.toFinset.filter (· ∈ B) := by
    ext
    simp
  have h := count_edges w B hi
  rw [← w.cons_tail_support] at h
  rw [keepEdges, filtered_card _ hw.isTrail.edges_nodup, he, he',
    filtered_card _ hw.support_nodup]
  by_cases ha : a ∈ B
  · simp only [List.filter_cons, ha, decide_true, if_pos rfl, if_true,
      List.length_cons] at h
    omega
  · simp only [List.filter_cons, ha, decide_false, Bool.false_eq_true, if_false] at h
    omega

private theorem spanning_path_keeps_edges {a b v : V} {w : G.Walk a b} {c : G.Walk v v}
    (hw : w.IsPath) (hc : c.IsCycle) (B : Finset V) (ha : a ∈ B)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B)
    (hs : w.support.toFinset = c.support.toFinset) (hl : w.length + 1 = c.length)
    (he : keepEdges B w ⊆ keepEdges B c) :
    b ∉ B ∧ keepEdges B w = keepEdges B c := by
  have hp := count_path hw B hi
  have hc' := count_cycle hc B hi
  have hle := card_le_card he
  rw [hs, if_pos ha] at hp
  have hb : b ∉ B := by
    intro hb
    rw [if_pos hb] at hp
    omega
  rw [if_neg hb] at hp
  exact ⟨hb, eq_of_subset_of_card_le he (by omega)⟩

end OMA.ChordsCut

namespace OMA.ChordsCubic

open SimpleGraph Finset
open OMA.ChordsCut

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

private theorem keptEdges_sub (B : Finset V) {a b u : V}
    (w : G.Walk a b) (c : G.Walk u u)
    (hbase : ∀ ⦃x y : V⦄, G.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y) :
    keepEdges B w ⊆ keepEdges B c := by
  intro e
  induction e using Sym2.ind with
  | h x y =>
    simp only [keepEdges, mem_filter, List.mem_toFinset, offSet_pair,
      ← Walk.adj_toSubgraph_iff_mem_edges]
    rintro ⟨hw, hx, hy⟩
    exact ⟨hbase (w.toSubgraph.adj_sub hw) hx hy, hx, hy⟩

private theorem odd_state_endpoint [DecidableRel G.Adj] {a b : V} {c : G.Walk a a}
    (hc : c.IsCycle) (B : Finset V) (ha : a ∈ B)
    (hB : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B)
    (hG : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset)
    (hbase : ∀ ⦃x y : V⦄, G.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y)
    (hodd : ∀ x ∉ B, (∃ y ∈ B, G.Adj x y) → Odd (G.degree x))
    (p : State G a b c.support.toFinset) :
    Odd (G.degree (head p)) ↔ head p ∈ c.support.toFinset := by
  have hr := state_support_as_finset p hG
  have hpr : head p ∈ c.support.toFinset :=
    (congrArg (fun s : Finset V => head p ∈ s) hr).mp
      (List.mem_toFinset.mpr (state_head_mem p))
  refine ⟨fun _ => hpr, fun _ => ?_⟩
  obtain ⟨w, hw, hs, hl⟩ := walk_of_state p
  have hs' : w.support.toFinset = c.support.toFinset := by
    rw [hs, List.toFinset_reverse, hr]
  have he := (state_from_cycle a c hc).choose_spec.2.2.1
  have hcard := List.toFinset_card_of_nodup p.property.1
  rw [hr, he] at hcard
  obtain ⟨hz, hk⟩ := spanning_path_keeps_edges hw hc B ha hB hs' (hl.trans hcard.symm)
    (keptEdges_sub B w c hbase)
  apply hodd _ hz
  by_contra! hnone
  have hnot : ¬w.Nil := by
    have hlen := p.property.2.2.2.1
    exact Walk.not_nil_iff_lt_length.mpr (by omega)
  have hsub : c.toSubgraph.neighborSet (head p) ⊆ w.toSubgraph.neighborSet (head p) := by
    intro y hy
    change c.toSubgraph.Adj (head p) y at hy
    have hyB : y ∉ B := fun hyB => hnone y hyB (c.toSubgraph.adj_sub hy)
    have he' : s(head p, y) ∈ keepEdges B c :=
      mem_filter.mpr ⟨List.mem_toFinset.mpr (Walk.adj_toSubgraph_iff_mem_edges.mp hy),
        (offSet_pair B _ _).mpr ⟨hz, hyB⟩⟩
    rw [← hk] at he'
    exact Walk.adj_toSubgraph_iff_mem_edges.mpr (List.mem_toFinset.mp (mem_filter.mp he').1)
  have hle := Set.ncard_le_ncard hsub
  rw [hc.ncard_neighborSet_toSubgraph_eq_two (List.mem_toFinset.mp hpr),
    hw.neighborSet_toSubgraph_endpoint hnot, Set.ncard_singleton] at hle
  omega

private theorem chain_in_cycle {a : V} (c : G.Walk a a) :
    c.support.IsChain c.toSubgraph.spanningCoe.Adj := by
  let D := c.toSubgraph.spanningCoe
  have hE : ∀ e ∈ c.edges, e ∈ D.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      exact D.mem_edgeSet.mpr (Walk.adj_toSubgraph_iff_mem_edges.mpr he)
  let w := c.transfer D (fun e he => hE e he)
  have hs : w.support = c.support := Walk.support_transfer _ _
  exact hs ▸ w.isChain_adj_support

private theorem rim_at_most_two {a : V} {c : G.Walk a a} (hc : c.IsCycle)
    {x y z v : V} (hv : v ∈ c.support)
    (hx : c.toSubgraph.Adj v x) (hy : c.toSubgraph.Adj v y) (hz : c.toSubgraph.Adj v z)
    (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  classical
  let D := c.toSubgraph.spanningCoe
  by_contra hyz
  have hsub : ({x,y,z} : Finset V) ⊆ D.neighborFinset v := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact D.mem_neighborFinset _ _ |>.mpr hx
    · exact D.mem_neighborFinset _ _ |>.mpr hy
    · exact D.mem_neighborFinset _ _ |>.mpr hz
  have hn := card_le_card hsub
  have hcard : D.degree v = 2 := by
    rw [← D.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact hc.ncard_neighborSet_toSubgraph_eq_two hv
  rw [D.card_neighborFinset_eq_degree, hcard] at hn
  simpa [hxy, hxz, hyz] using hn

private theorem snd_from_support {a u v : V} {w : G.Walk a a} {xs : List V}
    (h : w.support = u :: v :: xs) : w.snd = v := by
  cases w with
  | nil => simp at h
  | @cons _ y _ hadj p =>
    rw [Walk.support_cons, ← p.cons_tail_support] at h
    simpa [Walk.snd_cons] using (List.cons.inj (List.cons.inj h).2).1

/-- In the spanning case, the two distinct closing states give distinct cycles through the fixed edge. -/
private theorem second_cycle [DecidableRel G.Adj] {a : V} {c : G.Walk a a}
    (hc : c.IsCycle) (B : Finset V) (ha : a ∈ B)
    (hB : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B)
    (hG : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset)
    (hbase : ∀ ⦃x y : V⦄, G.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y)
    (hodd : ∀ x ∉ B, (∃ y ∈ B, G.Adj x y) → Odd (G.degree x)) :
    ∃ d : G.Walk a a, d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      d.toSubgraph.Adj a c.snd ∧ d.toSubgraph ≠ c.toSubgraph := by
  classical
  let R := c.support.toFinset
  obtain ⟨p, hp, hpR, hcard, hpVal⟩ := state_from_cycle a c hc
  have hr : 3 ≤ R.card := hcard.symm ▸ hc.three_le_length
  obtain ⟨q, hqp, hq⟩ := exists_second_closure hr
    (odd_state_endpoint hc B ha hB hG hbase hodd) p hp
  obtain ⟨d, hd, _, hdS⟩ := cycle_of_closure q hq
  have hqR := state_support_as_finset q hG
  have hds : d.support.toFinset = R := by
    rw [hdS, List.toFinset_cons, hqR, insert_eq_of_mem]
    exact hqR ▸ List.mem_toFinset.mpr (anchor_in_state q)
  obtain ⟨xs, hxs⟩ := q.property.2.2.1
  have hrev : d.reverse.support = a :: c.snd :: (xs.reverse ++ [a]) := by
    simp [Walk.support_reverse, hdS, hxs]
  have hfix := d.reverse.toSubgraph_adj_snd hd.reverse.not_nil
  rw [snd_from_support hrev, Walk.toSubgraph_reverse] at hfix
  refine ⟨d, hd, hds, hfix, ?_⟩
  intro heq
  let D := c.toSubgraph.spanningCoe
  have hpC : p.val.IsChain D.Adj := by
    rw [hpVal]
    simpa only [D, Walk.toSubgraph_reverse] using (chain_in_cycle c.reverse).tail
  have hqC : q.val.IsChain D.Adj := by
    have h := chain_in_cycle d
    rw [heq, hdS] at h
    exact h.tail
  let P : State D a c.snd R := ⟨p.val,p.property.1,hpC,p.property.2.2⟩
  let Q : State D a c.snd R := ⟨q.val,q.property.1,hqC,q.property.2.2⟩
  have hdeg v (hv : v ∈ R) x y z (_ : x ∈ R) (_ : y ∈ R) (_ : z ∈ R)
      (hx : D.Adj v x) (hy : D.Adj v y) (hz : D.Adj v z) (hxy : x ≠ y) (hxz : x ≠ z) :
      y = z := rim_at_most_two hc (List.mem_toFinset.mp hv) hx hy hz hxy hxz
  have hPQ : Q = P := state_unique_on_support hdeg P Q hpR
    (fun v hv => hqR ▸ List.mem_toFinset.mpr hv)
  exact hqp (Subtype.ext (congrArg (fun t : State D a c.snd R => t.val) hPQ))

end OMA.ChordsCubic

namespace OMA.ChordsAttachments

open SimpleGraph Finset OMA.S_opg_chords_of_longest_cycles

variable {V : Type} [Fintype V] [DecidableEq V]

end OMA.ChordsAttachments

namespace OMA.ChordsAttachments

open SimpleGraph Finset OMA.ChordsCubic OMA.S_opg_chords_of_longest_cycles

variable {V : Type} [Fintype V] [DecidableEq V]

end OMA.ChordsAttachments

namespace OMA.ChordsAttachments

open SimpleGraph Finset OMA.ChordsCubic OMA.ChordsCut

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}

end OMA.ChordsAttachments

theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R2_H2_R1_H1_R1.H2 := by
  intro V _ _ G _ a c hc B ha hB hG hbase hodd
  exact OMA.ChordsCubic.second_cycle hc B ha hB hG hbase hodd
