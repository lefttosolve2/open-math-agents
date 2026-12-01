import OMAStatements.S_mo_83940
import Mathlib

open OMA.S_mo_83940

private abbrev wins (a b : Fin 7) : Prop := (a-b : Fin 7) ∈ ([1,2,4] : List (Fin 7))
private theorem asymW : ∀ a b, wins a b → ¬ wins b a := by decide
private theorem commonW : ∀ a b, ∃ t, wins t a ∧ wins t b := by decide
private abbrev Core := Fin 7 × Bool × Bool
private abbrev Ix (n : ℕ) := Core × Fin n
private def pat {n} (p : BinaryMatrix n n × BinaryMatrix n n) (b : Bool) := if b then p.1 else p.2
private def anchor {n : ℕ} (hn : 2 ≤ n) (b : Bool) : Fin n := if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
private def Good {n} (hn : 2 ≤ n) (p : BinaryMatrix n n × BinaryMatrix n n) := ∀ b v : Bool, pat p b (anchor hn v) (anchor hn v) = v
private noncomputable def host {n} (hn : 2 ≤ n) (p : BinaryMatrix n n × BinaryMatrix n n) (x y : Ix n) : Bool := by
  classical
  exact if x.1 = y.1 then pat p x.1.2.1 x.2 y.2 else if wins x.1.1 y.1.1 then pat p x.1.2.1 x.2 (anchor hn x.1.2.2) else pat p y.1.2.1 (anchor hn y.1.2.2) y.2
private def repl {n} (t : Core) (a : Fin n) (x : Ix n) (hx : x.1 ≠ t) : Fin n ↪ Ix n where
  toFun i := if i = a then x else (t,i)
  inj' := by
    intro i j h
    by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi,hj] at h ⊢
    · exact False.elim (hx (congrArg Prod.fst h))
    · exact False.elim (hx (congrArg Prod.fst h.symm))
    · exact h
private theorem repl_app {n t a} {x : Ix n} {hx} (i) : repl t a x hx i = (if i = a then x else (t,i)) := rfl

private theorem member {n} (hn : 2 ≤ n) (p : BinaryMatrix n n × BinaryMatrix n n) (hp : Good hn p) : p ∈ smallHostPairs n (784 * n^2) := by
  classical
  let e := Fintype.equivFin (Ix n)
  let H := fun i j => host hn p (e.symm i) (e.symm j)
  have hc (b : Bool) : Covers (pat p b) H := by
    intro i j
    let x := e.symm i
    let y := e.symm j
    obtain ⟨k,hx,hy⟩ := commonW x.1.1 y.1.1
    let v := host hn p x y
    let t : Core := (k,b,v)
    have nx : x.1 ≠ t := by intro h; have h' : x.1.1 = k := congrArg Prod.fst h; rw [h'] at hx; exact asymW _ _ hx hx
    have ny : y.1 ≠ t := by intro h; have h' : y.1.1 = k := congrArg Prod.fst h; rw [h'] at hy; exact asymW _ _ hy hy
    let a := anchor hn v
    refine ⟨(repl t a x nx).trans e.toEmbedding,(repl t a y ny).trans e.toEmbedding, ⟨a, ?_⟩, ⟨a, ?_⟩, ?_⟩
    · simp [repl,x]
    · simp [repl,y]
    intro u w
    change host hn p (e.symm (e ((repl t a x nx) u))) (e.symm (e ((repl t a y ny) w))) = _
    simp only [Equiv.symm_apply_apply,repl_app]
    by_cases hu : u = a <;> by_cases hw : w = a
    · rw [if_pos hu, if_pos hw,hu,hw]; exact (hp b v).symm
    · rw [if_pos hu, if_neg hw,hu]; unfold host; rw [if_neg nx,if_neg (asymW _ _ hx)]
    · rw [if_neg hu, if_pos hw,hw]; unfold host; rw [if_neg (Ne.symm ny),if_pos hy]
    · rw [if_neg hu,if_neg hw]; unfold host; rw [if_pos rfl]
  refine ⟨_,_,H,?_,?_,by simpa [pat] using hc true,by simpa [pat] using hc false⟩
  · simp [Ix,Core]; omega
  · simp [Ix,Core]; nlinarith

private def fixM {n} (hn : 2 ≤ n) (M : BinaryMatrix n n) : BinaryMatrix n n := fun i j => if i = j ∧ i = anchor hn false then false else if i = j ∧ i = anchor hn true then true else M i j
private def fixP {n} (hn : 2 ≤ n) (p : BinaryMatrix n n × BinaryMatrix n n) := (fixM hn p.1, fixM hn p.2)
private theorem fixGood {n} (hn : 2 ≤ n) (p : BinaryMatrix n n × BinaryMatrix n n) : Good hn (fixP hn p) := by
  intro b v; cases b <;> cases v <;> simp [fixP,fixM,pat,anchor,Fin.ext_iff]
private def bits {n} (hn : 2 ≤ n) (M : BinaryMatrix n n) (v : Bool) := M (anchor hn v) (anchor hn v)
private theorem recover {n} (hn : 2 ≤ n) {M N : BinaryMatrix n n} (h : fixM hn M = fixM hn N) (hb : bits hn M = bits hn N) : M = N := by
  funext i j
  have h' := congrFun (congrFun h i) j
  by_cases h0 : i = j ∧ i = anchor hn false
  · obtain ⟨rfl,rfl⟩ := h0; exact congrFun hb false
  by_cases h1 : i = j ∧ i = anchor hn true
  · obtain ⟨rfl,rfl⟩ := h1; exact congrFun hb true
  simpa [fixM,h0,h1] using h'

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83940.main) := by
  classical
  intro h
  have he := (h 784).eventually_lt_const (show (0:ℝ) < 1/16 by norm_num)
  obtain ⟨n, hn, hlt⟩ := (Filter.eventually_ge_atTop 2 |>.and he).exists
  let S := smallHostPairs n (784*n^2)
  let f (p : BinaryMatrix n n × BinaryMatrix n n) : S × (Bool → Bool) × (Bool → Bool) := (⟨fixP hn p, member hn _ (fixGood hn p)⟩,bits hn p.1,bits hn p.2)
  have hi : Function.Injective f := by
    intro p q eq
    exact Prod.ext (recover hn (congrArg (fun z => z.1.val.1) eq) (congrArg (fun z => z.2.1) eq)) (recover hn (congrArg (fun z => z.1.val.2) eq) (congrArg (fun z => z.2.2) eq))
  have hc := Fintype.card_le_of_injective f hi
  have hs : Fintype.card S = S.ncard := by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have hR : Fintype.card (BinaryMatrix n n × BinaryMatrix n n) ≤ S.ncard * 16 := by simpa [hs] using hc
  change (S.ncard : ℝ) / Fintype.card (BinaryMatrix n n × BinaryMatrix n n) < 1/16 at hlt
  have hp : 0 < (Fintype.card (BinaryMatrix n n × BinaryMatrix n n) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_lt_iff₀ hp).mp at hlt
  have hh : (Fintype.card (BinaryMatrix n n × BinaryMatrix n n) : ℝ) ≤ S.ncard * 16 := by exact_mod_cast hR
  linarith
