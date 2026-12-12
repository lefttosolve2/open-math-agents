import OMAReductions.R_oeis_a279144_R1_H2_R3_H2_R1

-- Reduction oeis-a279144.R1.H2.R3.H2.R1.H2.R1 of step oeis-a279144.R1.H2.R3.H2.R1.H2
-- Credit: @vovakirdan
/-!
## A three-step return criterion for Rule 137

Sample only times 14+3k. A simultaneous dark state at (6,0), (7,1)
and (8,0) forces a birth at all three sites. One step later only
seven exterior values from the original generation matter. The six
odd neighbors of the three sites are then all dark, so the third
step complements the second.

H1 and H2 involve none of the three central sites. Together they are
equivalent to recurrence of the simultaneous dark state at the sampled
times. This is sufficient for the required period-six assertion, and
in fact forces an explicit period-three formula. The two exterior
conditions remain open.
-/
namespace OMA.R_oeis_a279144_R1_H2_R3_H2_R1_H2_R1
open OMA.S_oeis_a279144
open OMA.R_oeis_a279144_R1_H2_R3

-- Shrinking finite window, after the list evaluator of A279144Window.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a279144.R1.H2.R2.H1.R1.H1.lean#L16-L116 (via LTS Wiki)
private theorem base :
    cell 137 12 7 1 = true ∧ cell 137 13 7 1 = true ∧
    cell 137 14 6 0 = false ∧ cell 137 14 7 1 = false ∧ cell 137 14 8 0 = false := by
  let tab (f : ℤ → ℤ → Bool) :=
    (List.range 31).map fun (x : ℕ) => (List.range 30).map fun (y : ℕ) => f ((x:ℤ)-8) ((y:ℤ)-14)
  let get (g : List (List Bool)) (x y : ℤ) := (g.getD (x+8).toNat []).getD (y+14).toNat false
  let step (f : ℤ → ℤ → Bool) (x y : ℤ) :=
    (137 : ℕ).testBit ((f x y).toNat + 2*((f (x+1) y).toNat +
      (f (x-1) y).toNat + (f x (y+1)).toNat + (f x (y-1)).toNat))
  let grid : ℕ → List (List Bool) :=
    Nat.rec (tab (cell 137 0)) (fun _ g => tab (step (get g)))
  have read {α : Type} (f : ℕ → α) (n k : ℕ) (d : α) (hk : k < n) :
      ((List.range n).map f).getD k d = f k := by
    rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    simp
  have inside (f : ℤ → ℤ → Bool) (x y : ℤ) (hx : -8 ≤ x ∧ x ≤ 22) (hy : -14 ≤ y ∧ y ≤ 15) :
      get (tab f) x y = f x y := by
    unfold get tab
    rw [read _ 31 (x+8).toNat _ (by omega), read _ 30 (y+14).toNat _ (by omega)]
    congr <;> omega
  have valid (t : ℕ) (x y : ℤ) (hx : -8+t ≤ x ∧ x ≤ 22-(t:ℤ))
      (hy : -14+t ≤ y ∧ y ≤ 15-(t:ℤ)) : cell 137 t x y = get (grid t) x y := by
    induction t generalizing x y with
    | zero => exact (inside _ _ _ (by omega) (by omega)).symm
    | succ t ih =>
      change step (cell 137 t) x y = get (tab (step (get (grid t)))) x y
      rw [inside _ _ _ (by omega) (by omega)]
      unfold step
      rw [ih _ _ (by omega) (by omega),ih _ _ (by omega) (by omega),
        ih _ _ (by omega) (by omega),ih _ _ (by omega) (by omega),ih _ _ (by omega) (by omega)]
  rw [valid 12 7 1 (by decide) (by decide),valid 13 7 1 (by decide) (by decide),
    valid 14 6 0 (by decide) (by decide),valid 14 7 1 (by decide) (by decide),
    valid 14 8 0 (by decide) (by decide)]
  dsimp only [grid,step,tab,get]
  decide +kernel

private theorem odd_rule (t : ℕ) (x y : ℤ) (odd : (x+y)%2 = 1) :
    cell 137 (t+1) x y =
      !(cell 137 t (x+1) y || cell 137 t (x-1) y ||
         cell 137 t x (y+1) || cell 137 t x (y-1)) := by
  have b : ∀ a b c d e : Bool, (a = true → b ∧ c ∧ d ∧ e) →
      (137 : ℕ).testBit (a.toNat + 2*(b.toNat+c.toNat+d.toNat+e.toNat)) =
        !(b || c || d || e) := by decide
  exact b _ _ _ _ _ (local_rules.1 t x y odd)

private theorem middle (t : ℕ) :
    cell 137 (t+1) 7 1 = (!cell 137 t 7 1 ||
      (cell 137 t 8 1 ^^ cell 137 t 6 1 ^^ cell 137 t 7 2 ^^ cell 137 t 7 0)) := by
  have b : ∀ a b c d e : Bool, (b → a) → (c → a) → (d → a) → (e → a) →
      (137 : ℕ).testBit (a.toNat + 2*(b.toNat+c.toNat+d.toNat+e.toNat)) =
        (!a || (b ^^ c ^^ d ^^ e)) := by decide
  exact b (cell 137 t 7 1) (cell 137 t 8 1) (cell 137 t 6 1) (cell 137 t 7 2) (cell 137 t 7 0)
    (fun h => (local_rules.1 t 8 1 (by decide) h).2.1)
    (fun h => (local_rules.1 t 6 1 (by decide) h).1)
    (fun h => (local_rules.1 t 7 2 (by decide) h).2.2.2)
    (fun h => (local_rules.1 t 7 0 (by decide) h).2.2.1)

private theorem left (t : ℕ) : cell 137 (t+1) 6 0 =
    (!cell 137 t 6 0 || (cell 137 t 5 0 ^^ cell 137 t 7 0)) :=
  local_rules.2.2.2 t 6
private theorem right (t : ℕ) : cell 137 (t+1) 8 0 =
    (!cell 137 t 8 0 || (cell 137 t 7 0 ^^ cell 137 t 9 0)) :=
  local_rules.2.2.2 t 8

private theorem rim (t : ℕ) :
    cell 137 (t+1) 5 0 = !(cell 137 t 4 0 || cell 137 t 6 0 || cell 137 t 5 1) ∧
    cell 137 (t+1) 9 0 = !(cell 137 t 8 0 || cell 137 t 10 0 || cell 137 t 9 1) ∧
    cell 137 (t+1) 7 0 = !(cell 137 t 6 0 || cell 137 t 8 0 || cell 137 t 7 1) ∧
    cell 137 (t+1) 8 1 =
      !(cell 137 t 9 1 || cell 137 t 7 1 || cell 137 t 8 2 || cell 137 t 8 0) ∧
    cell 137 (t+1) 6 1 =
      !(cell 137 t 7 1 || cell 137 t 5 1 || cell 137 t 6 2 || cell 137 t 6 0) ∧
    cell 137 (t+1) 7 2 =
      !(cell 137 t 8 2 || cell 137 t 6 2 || cell 137 t 7 3 || cell 137 t 7 1) :=
  ⟨local_rules.2.2.2 t 5,local_rules.2.2.2 t 9,local_rules.2.2.2 t 7,
    odd_rule t 8 1 (by decide),odd_rule t 6 1 (by decide),odd_rule t 7 2 (by decide)⟩

/-- Simultaneous darkness at the three sites triggers a reset. Two
steps later the state is determined entirely by seven exterior bits.
The third step complements the second, even for an unsuccessful reset. -/
theorem three_steps (t : ℕ)
    (h : cell 137 t 6 0 = false ∧ cell 137 t 7 1 = false ∧ cell 137 t 8 0 = false) :
    let a := cell 137 t 4 0 || cell 137 t 5 1
    let b := cell 137 t 10 0 || cell 137 t 9 1
    let p := !(cell 137 t 9 1 || cell 137 t 8 2) ^^
             !(cell 137 t 5 1 || cell 137 t 6 2) ^^
             !(cell 137 t 8 2 || cell 137 t 6 2 || cell 137 t 7 3)
    cell 137 (t+1) 7 1 = true ∧ cell 137 (t+2) 7 1 = (!p) ∧
    cell 137 (t+3) 6 0 = (!a) ∧ cell 137 (t+3) 7 1 = p ∧ cell 137 (t+3) 8 0 = (!b) := by
  intro a b p
  obtain ⟨hl,hm,hr⟩ := h
  have l1 : cell 137 (t+1) 6 0 = true := by rw [left t,hl]; rfl
  have m1 : cell 137 (t+1) 7 1 = true := by rw [middle t,hm]; rfl
  have r1 : cell 137 (t+1) 8 0 = true := by rw [right t,hr]; rfl
  obtain ⟨u,v,c,e,w,n⟩ := rim t
  have l2 : cell 137 (t+2) 6 0 = a := by
    rw [left (t+1),l1,u,c,hl,hr,hm]
    simp [a]
  have r2 : cell 137 (t+2) 8 0 = b := by
    rw [right (t+1),r1,c,v,hl,hr,hm]
    simp [b]
  have m2 : cell 137 (t+2) 7 1 = (!p) := by
    rw [middle (t+1),m1,e,w,n,c,hl,hr,hm]
    simp only [Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false]
    have parity : ∀ x y z : Bool, (x ^^ y ^^ z ^^ true) = !(x ^^ y ^^ z) := by decide
    exact parity _ _ _
  obtain ⟨u',v',c',e',w',n'⟩ := rim (t+1)
  refine ⟨m1,m2,?_,?_,?_⟩
  · rw [left (t+2),l2,u',c',l1]
    simp
  · rw [middle (t+2),m2,e',w',n',c',l1,r1,m1]
    simp
  · rw [right (t+2),r2,c',v',l1,r1]
    simp

/-- At each sampled time both flanks contain a live site. -/
def H1 : Prop :=
  ∀ k : ℕ, let t := 14+3*k
    (cell 137 t 4 0 || cell 137 t 5 1) = true ∧
    (cell 137 t 10 0 || cell 137 t 9 1) = true

/-- Of the three overlapping exterior neighborhoods an even number are
empty. This allows two simultaneous empty neighborhoods. -/
def H2 : Prop :=
  ∀ k : ℕ, let t := 14+3*k
    (!(cell 137 t 9 1 || cell 137 t 8 2) ^^
     !(cell 137 t 5 1 || cell 137 t 6 2) ^^
     !(cell 137 t 8 2 || cell 137 t 6 2 || cell 137 t 7 3)) = false

theorem reset_iff :
    (∀ k : ℕ, let t := 14+3*k
      cell 137 t 6 0 = false ∧ cell 137 t 7 1 = false ∧ cell 137 t 8 0 = false) ↔ H1 ∧ H2 := by
  constructor
  · intro dark
    have facts (k : ℕ) := three_steps (14+3*k) (dark k)
    have next (k : ℕ) : cell 137 (14+3*k+3) 6 0 = false ∧
        cell 137 (14+3*k+3) 7 1 = false ∧ cell 137 (14+3*k+3) 8 0 = false := by
      rw [show 14+3*k+3 = 14+3*(k+1) by omega]
      exact dark (k+1)
    constructor
    · intro k t
      obtain ⟨_,_,a,_,b⟩ := facts k
      obtain ⟨x,_,z⟩ := next k
      rw [x] at a
      rw [z] at b
      have flip : ∀ x : Bool, false = (!x) → x = true := by decide
      exact ⟨flip _ a,flip _ b⟩
    · intro k
      exact (facts k).2.2.2.1.symm.trans (next k).2.1
  · rintro ⟨h1,h2⟩ k
    induction k with
    | zero => exact base.2.2
    | succ k ih =>
      have step := three_steps (14+3*k) ih
      obtain ⟨_,_,a,p,b⟩ := step
      obtain ⟨x,y⟩ := h1 k
      have z := h2 k
      dsimp only at z ⊢
      rw [show 14+3*(k+1) = 14+3*k+3 by omega]
      exact ⟨a.trans (by rw [x]; rfl),p.trans z,b.trans (by rw [y]; rfl)⟩

/-- The two rim conditions suffice for a stronger, exact period-three
formula and the specified phase, starting from generation twelve. -/
theorem phase (flanks : H1) (parity : H2) (t : ℕ) (lo : 12 ≤ t) :
    cell 137 t 7 1 = decide (t%3 ≠ 2) := by
  by_cases small : t < 14
  · rcases (by omega : t = 12 ∨ t = 13) with rfl|rfl
    · exact base.1
    exact base.2.1
  obtain ⟨k,eq⟩ : ∃ k : ℕ, t = 14+3*k ∨ t = 14+3*k+1 ∨ t = 14+3*k+2 :=
    ⟨(t-14)/3,by omega⟩
  have dark := reset_iff.mpr ⟨flanks,parity⟩ k
  obtain ⟨one,two,_⟩ := three_steps (14+3*k) dark
  have zero := parity k
  dsimp only at zero
  rcases eq with e|e|e
  · rw [e,show (14+3*k)%3 = 2 by omega]
    exact dark.2.1
  · rw [e,show (14+3*k+1)%3 = 0 by omega]
    exact one
  · rw [e,show (14+3*k+2)%3 = 1 by omega]
    exact two.trans (by rw [zero]; rfl)

theorem main : H1 → H2 → OMA.R_oeis_a279144_R1_H2_R3_H2_R1.H2 := by
  intro flanks parity t lo
  rw [phase flanks parity (t+6) (by omega), phase flanks parity t lo,
    show (t+6)%3 = t%3 by omega]

end OMA.R_oeis_a279144_R1_H2_R3_H2_R1_H2_R1
