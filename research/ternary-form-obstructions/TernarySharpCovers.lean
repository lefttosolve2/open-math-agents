import TernarySingleCover

namespace TernaryObstructions.SharpCovers

open Finset

/-- Six congruence obstructions suffice when only one is required per row. -/
theorem six_prime_example :
    ∃ n : ℕ, ∃ P : Finset ℕ, 210125<n ∧ n%8=7 ∧ P.card=6 ∧
      (∀ p∈P, p.Prime ∧ p%4=3) ∧
      ∀ i<21, ∃ p∈P, n%p = 125*(2*i+1)^2%p := by
  let P : Finset ℕ := {3,7,11,43,47,59}
  refine ⟨212311991,P,by decide,by decide,by decide,by decide +kernel,?_⟩
  have table : ∀ i : Fin 21, ∃ p∈P, 212311991%p = 125*(2*i.val+1)^2%p := by decide +kernel
  exact fun i hi => table ⟨i,hi⟩

def primeSet : Finset ℕ := {3,7,11,19,23,31,43,47,59,67,71,79,83,103,107,127,131,139,151}

def offset : ℕ := 79920633943619681345336950724843827051583320727235973941300325943

def period : ℕ := 144454664985267433148528209593905888644621731111640255322236360392

private def exactAt (p e d : ℕ) : Prop := p^e ∣ d ∧ ¬p^(e+1) ∣ d ∧ p^(e+1) ∣ period
private instance (p e d : ℕ) : Decidable (exactAt p e d) := by unfold exactAt; infer_instance

private theorem certificates :
    ∀ i : Fin 21, 2 ≤ (primeSet.filter (fun p =>
      let d := offset-125*(2*i.val+1)^2
      exactAt p 1 d ∨ exactAt p 3 d)).card := by decide +kernel

private theorem exact_on_progression {p e d : ℕ} (pp : p.Prime) (hd : 0<d)
    (h : exactAt p e d) (k : ℕ) : padicValNat p (d+period*k)=e := by
  obtain ⟨low,high,step⟩ := h
  have move : p^(e+1) ∣ period*k := step.trans (dvd_mul_right ..)
  have dlow : p^e ∣ d+period*k :=
    dvd_add low ((pow_dvd_pow p (show e≤e+1 by omega)).trans move)
  have dhigh : ¬p^(e+1) ∣ d+period*k := fun h' => high ((Nat.dvd_add_left move).mp h')
  have nz : d+period*k≠0 := by omega
  rw [←Nat.factorization_def _ pp]
  have lo := (pp.pow_dvd_iff_le_factorization nz).mp dlow
  have hi := mt (pp.pow_dvd_iff_le_factorization nz).mpr dhigh
  omega

/-- A fixed set of nineteen distinct primes gives two genuine odd-valuation
obstructions per row on an entire arithmetic progression. The set is selected
to cover the rows; additional inert primes can also divide the residuals. -/
theorem nineteen_prime_progression :
    0<period ∧ primeSet.card=19 ∧ (∀ p∈primeSet, p.Prime ∧ p%4=3) ∧
      ∀ k : ℕ, let n := offset+period*k
        210125<n ∧ n%8=7 ∧ ∀ i<21, 2 ≤ (primeSet.filter (fun p =>
          Odd (padicValNat p (n-125*(2*i+1)^2)))).card := by
  have all : ∀ p∈primeSet,p.Prime ∧ p%4=3 := by decide +kernel
  refine ⟨by decide,by decide,all,?_⟩
  intro k
  have base : 210125<offset := by decide
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.add_mod,Nat.mul_mod,show period%8=0 by decide,show offset%8=7 by decide]
    simp
  · intro i hi
    have eb : 125*(2*i+1)^2≤210125 := by
      have tab : ∀ j : Fin 21, 125*(2*j.val+1)^2≤210125 := by decide +kernel
      exact tab ⟨i,hi⟩
    refine (certificates ⟨i,hi⟩).trans (Finset.card_le_card ?_)
    intro p hp
    obtain ⟨mem,h⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨mem,?_⟩
    rw [show offset+period*k-125*(2*i+1)^2 = (offset-125*(2*i+1)^2)+period*k by omega]
    change exactAt p 1 (offset-125*(2*i+1)^2) ∨ exactAt p 3 (offset-125*(2*i+1)^2) at h
    rcases h with e|e
    · rw [exact_on_progression (all p mem).1 (by omega) e k]
      decide
    · rw [exact_on_progression (all p mem).1 (by omega) e k]
      decide

/-- One member of the progression is represented at the next odd argument,
43. The finite obstruction count therefore places no requirement on that row. -/
theorem represented_at_forty_three :
    ∃ k x y : ℕ, offset+period*k = x^2+y^2+125*43^2 := by
  exact ⟨39475492548148216401109774377383855334764073668966595366658679486,
    68710412030810434262552166537210731667075401227324645277308893861,
    31325681632287466834559372369669409088333199020885950665948772747,by decide +kernel⟩

private theorem square_residues (x : ℕ) : x^2%4=0 ∨ x^2%4=1 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt x (by decide : 0<4)
  interval_cases x%4 <;> decide

/-- All representations of a member of the progression have third coordinate
at least 43. Even third coordinates are excluded modulo four. -/
theorem progression_coordinate_bound (k x y z : ℕ)
    (rep : offset+period*k=x^2+y^2+125*z^2) : 43≤z := by
  obtain ⟨_,_,pr,progress⟩ := nineteen_prime_progression
  obtain ⟨size,mod8,hit⟩ := progress k
  have odd : Odd z := by
    by_contra notOdd
    obtain ⟨r,rfl⟩ := Nat.not_odd_iff_even.mp notOdd
    have zero : (125*(r+r)^2)%4=0 := by
      apply Nat.mod_eq_zero_of_dvd
      exact ⟨125*r^2,by ring⟩
    have m := congrArg (fun a : ℕ => a%4) rep
    have h4 : (offset+period*k)%4=3 := by omega
    change (offset+period*k)%4=(x^2+y^2+125*(r+r)^2)%4 at m
    rw [h4,Nat.add_mod,zero,Nat.add_mod] at m
    rcases square_residues x with hx|hx <;> rcases square_residues y with hy|hy <;> omega
  by_contra! lt
  obtain ⟨j,rfl⟩ := odd
  have jsmall : j<21 := by omega
  have enough := hit j jsmall
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < (primeSet.filter (fun p =>
    Odd (padicValNat p (offset+period*k-125*(2*j+1)^2)))).card)
  obtain ⟨pm,ho⟩ := Finset.mem_filter.mp hp
  have pp := (pr p pm).1
  let r := offset+period*k-125*(2*j+1)^2
  change Odd (padicValNat p r) at ho
  have belong : p∈r.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,Nat.factorization_def _ pp]
    obtain ⟨u,h⟩ := ho
    omega
  have residual : r=x^2+y^2 := by dsimp [r]; omega
  have even := Nat.eq_sq_add_sq_iff.mp ⟨x,y,residual⟩ p belong (pr p pm).2
  exact (Nat.not_even_iff_odd.mpr ho) even

/-- Arbitrarily large represented integers congruent to seven modulo eight
have least possible third coordinate exactly 43. -/
theorem unbounded_minimum_forty_three (B : ℕ) :
    ∃ n>B, n%8=7 ∧ (∃ x y : ℕ, n=x^2+y^2+125*43^2) ∧
      ∀ x y z : ℕ, n=x^2+y^2+125*z^2 → 43≤z := by
  obtain ⟨k,x,y,h⟩ := represented_at_forty_three
  let j := B+1
  let t := k+2*x*j+period*j^2
  let n := offset+period*t
  have rep : n=(x+period*j)^2+y^2+125*43^2 := by
    calc
      n = (offset+period*k)+2*x*period*j+(period*j)^2 := by dsimp [n,t]; ring
      _ = _ := by rw [h]; ring
  have pos := nineteen_prime_progression.1
  have large : B<x+period*j := by
    have m := Nat.mul_le_mul_right j pos
    dsimp [j] at *
    omega
  have sq : x+period*j≤(x+period*j)^2 := Nat.le_self_pow (by decide) _
  exact ⟨n,by omega,(nineteen_prime_progression.2.2.2 t).2.1,
    ⟨x+period*j,y,rep⟩,progression_coordinate_bound t⟩

end TernaryObstructions.SharpCovers
