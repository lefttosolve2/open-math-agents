import OMAStatements.S_oeis_a253202

namespace SemiprimeCircle
open ArithmeticFunction

private theorem edge {n : ℕ} [NeZero n] (x y : ZMod n) (h : (cardFactors (2*(x+y).val+3) = 2 ∧ ((x+y).val+1 < n → cardFactors (2*((x+y).val+n)+3) = 2))) :
    cardFactors (2*(x.val+y.val)+3) = 2 := by
  have hx := x.val_lt
  have hy := y.val_lt
  by_cases small : x.val+y.val<n
  · exact ZMod.val_add_of_lt small ▸ h.1
  · have eq := ZMod.val_add_val_of_le (le_of_not_gt small)
    rw [eq]
    exact h.2 (by omega)

theorem reflections {n r s : ℕ} (hn : 0 < n) (hrs : r < s) (hs : s < n)
    (cop : Nat.Coprime (s-r) n) (hr : (cardFactors (2*r+3) = 2 ∧ (r+1 < n → cardFactors (2*(r+n)+3) = 2))) (ht : (cardFactors (2*s+3) = 2 ∧ (s+1 < n → cardFactors (2*(s+n)+3) = 2))) : (∃ f : Equiv.Perm (Fin (2*n)), ∀ i : Fin (2*n), cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2*n) := ⟨by omega⟩
  let d := ZMod.unitOfCoprime (s-r) cop
  let x (t : ℕ) : ZMod n := (d : ZMod n) * t
  let y (t : ℕ) : ZMod n := (r : ZMod n) - x t
  have next (t : ℕ) : x (t+1) + y t = s := by
    have hd : (d : ZMod n) = (s : ZMod n) - r := by
      simp [d, ZMod.coe_unitOfCoprime, Nat.cast_sub hrs.le]
    dsimp [x,y]
    push_cast
    rw [hd]
    ring
  have eqx {a b : ℕ} (ha : a < n) (hb : b < n) (e : (x a).val=(x b).val) : a=b := by
    have h := ZMod.val_injective n e
    have c : (a : ZMod n) = b := d.mul_right_inj.mp h
    simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using (ZMod.natCast_eq_natCast_iff' a b n).mp c
  let f (i : Fin (2*n)) : Fin (2*n) :=
    if i.val%2=0 then ⟨2*(x (i.val/2)).val, by have := (x (i.val/2)).val_lt; omega⟩
    else ⟨2*(y (i.val/2)).val+1, by have := (y (i.val/2)).val_lt; omega⟩
  have inj : Function.Injective f := by
    intro i j e
    have v := congrArg Fin.val e
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    by_cases ei : i.val%2=0 <;> by_cases ej : j.val%2=0 <;> simp only [f,ei,ej,if_true,if_false] at v
    · have h := eqx (a:=i.val/2) (b:=j.val/2) (by omega) (by omega) (by omega)
      omega
    · omega
    · omega
    · have ey : y (i.val/2) = y (j.val/2) := ZMod.val_injective n (by omega)
      have ex : x (i.val/2) = x (j.val/2) := sub_right_inj.mp ey
      have h := eqx (by omega) (by omega) (congrArg ZMod.val ex)
      omega
  refine ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩, ?_⟩
  intro i
  change cardFactors (((f i).val+1)+((f (finRotate (2*n) i)).val+1))=2
  let j := finRotate (2*n) i
  have rot : j.val = if i.val+1=2*n then 0 else i.val+1 := by
    dsimp [j]
    generalize he : 2*n = N at i ⊢
    cases N with
    | zero => exact Fin.elim0 i
    | succ N =>
      rw [coe_finRotate]
      split <;> rename_i h
      · subst i; simp
      · have hi := Fin.val_lt_last h
        rw [if_neg (show i.val+1 ≠ N+1 by omega)]
  change cardFactors (((f i).val+1)+((f j).val+1))=2
  have hi := i.isLt
  by_cases even : i.val%2=0
  · have ne : j.val%2 ≠ 0 := by rw [rot]; split <;> omega
    have same : j.val/2=i.val/2 := by rw [rot]; split <;> omega
    have e : x (i.val/2) + y (i.val/2) = r := by dsimp [y]; abel
    have good := edge (x (i.val/2)) (y (i.val/2)) (by rwa [e,ZMod.val_natCast,Nat.mod_eq_of_lt (hrs.trans hs)])
    simp [f,even,ne,same]
    convert good using 2 <;> omega
  · have je : j.val%2=0 := by rw [rot]; split <;> omega
    have step : x (j.val/2) = x (i.val/2+1) := by
      by_cases last : i.val+1=2*n
      · have a : j.val=0 := by simp [rot,last]
        have b : i.val/2+1=n := by omega
        simp [a,b,x]
      · have a : j.val/2=i.val/2+1 := by rw [rot,if_neg last]; omega
        rw [a]
    have e : x (j.val/2) + y (i.val/2) = s := step ▸ next (i.val/2)
    have good := edge (x (j.val/2)) (y (i.val/2)) (by rwa [e,ZMod.val_natCast,Nat.mod_eq_of_lt hs])
    simp [f,even,je]
    convert good using 2 <;> omega

end SemiprimeCircle

namespace OMA.R_oeis_a253202_R2
open SemiprimeCircle ArithmeticFunction

/-- Directly certify the exceptional small half-lengths. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → n ≤ 22 → (∃ f : Equiv.Perm (Fin (2*n)), ∀ i : Fin (2*n), cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2)

/-- Two reflections of the odd and even labels suffice beyond the initial range.
Each offset requires at most two ordinary semiprimality tests. -/
def H2 : Prop := ∀ n : ℕ, 22 < n → ∃ r s : ℕ, r < s ∧ s < n ∧
  Nat.Coprime (s-r) n ∧ (cardFactors (2*r+3) = 2 ∧ (r+1 < n → cardFactors (2*(r+n)+3) = 2)) ∧ (cardFactors (2*s+3) = 2 ∧ (s+1 < n → cardFactors (2*(s+n)+3) = 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a253202.main := by
  intro small large n hn
  by_cases h : n ≤ 22
  · exact small n hn h
  · obtain ⟨r,s,hrs,hs,hg,hr,ht⟩ := large n (by omega)
    exact reflections (by omega) hrs hs hg hr ht

end OMA.R_oeis_a253202_R2
