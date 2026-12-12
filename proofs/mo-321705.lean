import OMAStatements.S_mo_321705
import Mathlib

/-!
# A uniform stopping layer via the two ordinary characters

Projection to the étale coordinate and its kernel both embed into
cyclic groups of exponent dividing p^r. The off-diagonal term does
not affect this estimate. Every orbit of the procyclic p-group
has p-power size, hence its length divides the same bound.
-/

namespace OMA.P321705

lemma bound (A : Type) [AddCommGroup A] [IsAddCyclic A] (d : ℕ)
    (h : ∀ a : A, d • a = 0) : Nat.card A ∣ d := by
  obtain ⟨a,ha⟩ := IsAddCyclic.exists_ofOrder_eq_natCard (α:=A)
  rw [← ha]
  exact addOrderOf_dvd_of_nsmul_eq_zero (h a)

lemma projection {G A : Type} [AddCommGroup G] [AddCommGroup A] [IsAddCyclic A]
    (f : G →+ A) (d : ℕ) (h : ∀ x, d • f x = 0) : Nat.card f.range ∣ d := by
  apply bound
  rintro ⟨a,x,rfl⟩
  exact Subtype.ext (h x)

lemma periodic {p b : ℕ} (hp : p.Prime) {G : Type} [Finite G]
    (h : Nat.card G ∣ p^b) (s : G → G) (x : G) (m : ℕ)
    (ht : Function.IsPeriodicPt s (p^m) x) : Function.IsPeriodicPt s (p^b) x := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp ht.minimalPeriod_dvd
  have hle := Function.minimalPeriod_le_card (f:=s) (x:=x)
  rw [hk,← Nat.card_eq_fintype_card] at hle
  have hl : k ≤ b := (Nat.pow_le_pow_iff_right hp.one_lt).mp
    (hle.trans (Nat.le_of_dvd (pow_pos hp.pos b) h))
  rw [Function.isPeriodicPt_iff_minimalPeriod_dvd,hk]
  exact pow_dvd_pow _ hl

end OMA.P321705

open OMA.P321705

theorem OMA.solution : type_of% @OMA.S_mo_321705.main := by
  intro p hp r n c H s rows horb
  let : NeZero (p^n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f : H →+ ZMod (p^n) :=
    { toFun := fun x => x.val.2
      map_zero' := rfl
      map_add' := by intros; rfl }
  let g : f.ker →+ ZMod (p^n) :=
    { toFun := fun x => x.val.val.1
      map_zero' := rfl
      map_add' := by intros; rfl }
  have hi : Function.Injective g := by
    intro x y hx
    have h1 : x.val.val.2 = 0 := x.property
    have h2 : y.val.val.2 = 0 := y.property
    exact Subtype.ext (Subtype.ext (Prod.ext hx (h1.trans h2.symm)))
  have hf := projection f (p^r) (fun x => (rows x).2)
  have hg : Nat.card f.ker ∣ p^r := by
    apply (AddSubgroup.card_dvd_of_injective g.rangeRestrict
      (fun x y he => hi (congrArg Subtype.val he))).trans
    apply projection
    intro x
    have hx : x.val.val.2 = 0 := x.property
    change p^r • x.val.val.1 = 0
    simpa only [hx,mul_zero,add_zero] using (rows x.val).1
  have hcard : Nat.card H ∣ p^(2*r) := by
    rw [f.ker.card_eq_card_quotient_mul_card_addSubgroup,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv,
      two_mul, pow_add]
    exact Nat.mul_dvd_mul hf hg
  refine ⟨hcard,?_⟩
  intro x
  obtain ⟨m,hm⟩ := horb x
  refine ⟨?_,periodic hp hcard s x m hm⟩
  obtain ⟨k,hk⟩ := hcard
  rw [hk,mul_comm,mul_smul,card_nsmul_eq_zero',smul_zero]
