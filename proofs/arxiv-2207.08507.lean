import OMAStatements.S_arxiv_2207_08507
import Mathlib
import Mathlib.SetTheory.Cardinal.NatCard
open scoped BigOperators

private theorem char_three {F : Type} [Field F] [Fintype F] (h27 : Fintype.card F = 27) : (3 : F) = 0 := by
  obtain ⟨p,hChar,n,hPrime,hCard⟩ := FiniteField.card' F
  have hpDiv : p ∣ 3^3 := by
    change p ∣ 27
    rw [← h27, hCard]
    exact dvd_pow_self p (Nat.ne_of_gt n.pos)
  have hpeq : p=3 := Nat.prime_eq_prime_of_dvd_pow hPrime (by norm_num) hpDiv
  subst p
  letI : CharP F 3 := hChar
  exact CharP.cast_eq_zero F 3

private theorem square_pow_thirteen {F : Type} [Field F] [Fintype F]
 (h27 : Fintype.card F = 27) (a : F) (ha : a≠0) (hs : IsSquare a) :
 a^13=1 := by
  obtain ⟨c,rfl⟩ := hs
  have hc : c ≠ 0 := by
    intro h
    simp [h] at ha
  have h := FiniteField.pow_card_sub_one_eq_one c hc
  rw [h27] at h
  norm_num at h
  calc
    (c*c)^13 = c^26 := by ring
    _ = 1 := h


private theorem end_pow_iff {α : Type} (f : α → α) (h : ∀ x, f^[13] x = x) :
    (show Function.End α from f)^13 = 1 := by
  change f^[13] = id
  funext x
  exact h x

private theorem affine_iter {F : Type} [Field F] (a b t : F)
    (ht : a*t+b=t) :
    ∀ n : ℕ, ∀ x : F,
      (fun y : F => a*y+b)^[n] x - t = a^n*(x-t) := by
  intro n
  induction n with
  | zero =>
      intro x
      simp
  | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply']
      calc
        a * (fun y : F => a*y+b)^[n] x + b - t =
            a * ((fun y : F => a*y+b)^[n] x - t) := by linear_combination ht
        _ = a * (a^n*(x-t)) := by rw [ih]
        _ = a^(n+1)*(x-t) := by ring

private theorem affine_pow {F : Type} [Field F] (a b : F)
    (ha : a≠1) (hapow : a^13=1) :
    (fun y : F => a*y+b)^[13] = id := by
  let t : F := b/(1-a)
  have ht : a*t+b=t := by
    dsimp [t]
    have hne : 1-a≠0 := sub_ne_zero.mpr (Ne.symm ha)
    field_simp [hne]
    ring
  funext x
  have h := affine_iter a b t ht 13 x
  rw [hapow,one_mul] at h
  exact sub_left_inj.mp h

open Function
open Equiv.Perm

private theorem fixed_mod_subtype {α : Type} [Fintype α] [DecidableEq α]
    {p : ℕ} [hp : Fact p.Prime]
    (f : α → α) (S : Finset α)
    (hS : S.image f = S)
    (hPow : f^[p] = id) :
    ∃ g : Function.End S,
      (∀ x : S, (g x).val = f x.val) ∧
      S.card ≡ Nat.card g.fixedPoints [MOD p] := by
  classical
  let g : Function.End S := fun x =>
    ⟨f x.val, by
      have hh : f x.val ∈ S.image f :=
        Finset.mem_image.mpr ⟨x.val,x.property,rfl⟩
      rw [hS] at hh
      exact hh⟩
  have hgval : ∀ x : S, (g x).val = f x.val := fun _ => rfl
  have hIter : ∀ n : ℕ, ∀ x : S,
      (g^[n] x).val = f^[n] x.val := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact (ih (g x)).trans (by rw [hgval])
  have hg : g ^ p ^ 1 = 1 := by
    simp only [pow_one]
    change g^[p] = id
    funext x
    apply Subtype.ext
    have := hIter p x
    rw [congrFun hPow x.val] at this
    exact this
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := p) (n := 1) hg
  have hmod' : S.card ≡ Nat.card g.fixedPoints [MOD p] := by
    simpa [Nat.card_eq_fintype_card] using hmod
  exact ⟨g,hgval,hmod'⟩

private theorem translate_three {F : Type} [Field F] [Fintype F]
    (h27 : Fintype.card F = 27) (b : F) :
    (fun x : F => x+b)^[3] = id := by
  funext x
  change ((x+b)+b)+b = x
  have h3 : (3:F)=0 := char_three h27
  calc
    ((x+b)+b)+b = x+3*b := by ring
    _ = x := by rw [h3,zero_mul,add_zero]

private theorem affine_no_fixed_seventeen {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (h27 : Fintype.card F = 27)
    (a b : F) (ha0 : a≠0) (hs : IsSquare a)
    (hne : a≠1 ∨ b≠0)
    (S : Finset F) (hcard : S.card=17)
    (hS : S.image (fun x => a*x+b) = S) : False := by
  let f : F → F := fun x => a*x+b
  by_cases ha1 : a=1
  · have hb0 : b≠0 := by
      rcases hne with hh | hh
      · exact False.elim (hh ha1)
      · exact hh
    have hPow3 : f^[3]=id := by
      simpa only [f, ha1, one_mul] using translate_three h27 b
    letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    obtain ⟨g,hg,hmod⟩ :=
      fixed_mod_subtype f S hS hPow3 (p := 3)
    have hEmpty : IsEmpty g.fixedPoints := ⟨fun x => by
      have hx : g x.val=x.val := Function.mem_fixedPoints_iff.mp x.property
      have hx' : a*x.val.val+b=x.val.val := by
        calc
          a*x.val.val+b = (g x.val).val := (hg x.val).symm
          _ = x.val.val := congrArg Subtype.val hx
      have hz : b=0 := by
        calc
          b = (a*x.val.val+b)-x.val.val := by rw [ha1]; ring
          _ = 0 := by rw [hx']; ring
      exact hb0 hz⟩
    have hfix : Nat.card g.fixedPoints=0 :=
      Nat.card_eq_zero.mpr (Or.inl hEmpty)
    rw [hcard,hfix] at hmod
    change 17 % 3 = 0 % 3 at hmod
    omega


  · have hPow13 : f^[13]=id := affine_pow a b ha1 (square_pow_thirteen h27 a ha0 hs)
    letI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    obtain ⟨g,hg,hmod⟩ :=
      fixed_mod_subtype f S hS hPow13 (p := 13)
    have hunique : ∀ x y : S, g x=x → g y=y → x=y := by
      intro x y hx hy
      have hx' : a*x.val+b=x.val := by
        calc
          a*x.val+b = (g x).val := (hg x).symm
          _ = x.val := congrArg Subtype.val hx
      have hy' : a*y.val+b=y.val := by
        calc
          a*y.val+b = (g y).val := (hg y).symm
          _ = y.val := congrArg Subtype.val hy
      have hxy : (a-1)*(x.val-y.val)=0 := by
        linear_combination hx' - hy'
      rcases mul_eq_zero.mp hxy with hh|hh
      · exact False.elim (ha1 (sub_eq_zero.mp hh))
      · exact Subtype.ext (sub_eq_zero.mp hh)
    have hsub : Subsingleton g.fixedPoints := ⟨fun x y => by
      apply Subtype.ext
      exact hunique x.val y.val (Function.mem_fixedPoints_iff.mp x.property)
        (Function.mem_fixedPoints_iff.mp y.property)⟩
    have hfix : Nat.card g.fixedPoints ≤ 1 :=
      (Finite.card_le_one_iff_subsingleton).2 hsub
    rw [hcard] at hmod
    change 17 % 13 = (Nat.card g.fixedPoints) % 13 at hmod
    omega


theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08507.main := by
  intro F hField hFin hDec h27 a b ha hs hnon S hcard hImg
  exact affine_no_fixed_seventeen h27 a b ha hs hnon S hcard hImg
