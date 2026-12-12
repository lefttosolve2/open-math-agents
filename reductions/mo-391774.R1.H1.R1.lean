import OMAReductions.R_mo_391774_R1

-- Reduction mo-391774.R1.H1.R1 of step mo-391774.R1.H1
-- Credit: @bravehon8690

namespace OMA.R_mo_391774_R1_H1_R1

/-!
The natural-number input to this reduction is motivated by OpenAI,
Single-fold Diophantine representations (2026),
https://github.com/openai/math/blob/main/lean/docs/242.md.
We do not import that result. H1 asks for its polynomial projection
special case. H2 is an additional hypothesis over the integers.
-/

open OMA.S_mo_391774 MvPolynomial

theorem subst_eval {α β : Type} (f : β → ℤ) (g : α → MvPolynomial β ℤ)
    (p : MvPolynomial α ℤ) :
    eval f (bind₁ g p) = eval (fun i => eval f (g i)) p :=
  eval₂Hom_bind₁ (RingHom.id ℤ) f g p

theorem zero_pair (x y : ℤ) : x^2 + y^2 = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]
  · rintro ⟨rfl,rfl⟩
    norm_num

/-- A single nonnegative input suffices, even for negative arguments. -/
theorem code_inj (x y : ℤ) (h : (3*x+1)^2 = (3*y+1)^2) : x = y := by
  have he : (3*x+1-(3*y+1)) * (3*x+1+(3*y+1)) = 0 := by nlinarith
  rcases mul_eq_zero.mp he with h'|h' <;> omega

theorem encode {k : ℕ} (P : MvPolynomial (Fin (k+1)) ℤ) :
    ∃ R : MvPolynomial (Option (Bool × Fin (k+1))) ℤ, ∀ n : ℤ,
      (witnesses P n).Nonempty ↔
        ∃ v : Bool × Fin (k+1) → ℤ, (∀ j, 0 ≤ v j) ∧
          eval (fun o => o.elim ((3*n+1)^2) v) R = 0 := by
  let d (j : Fin (k+1)) : MvPolynomial (Option (Bool × Fin (k+1))) ℤ :=
    X (some (true,j)) - X (some (false,j))
  refine ⟨(bind₁ d P)^2 + (X none - (3*d 0 + 1)^2)^2, ?_⟩
  intro n
  simp only [map_add,map_pow,map_sub,map_mul,map_ofNat,map_one,eval_X,subst_eval,
    d,Option.elim_none,zero_pair,sub_eq_zero]
  constructor
  · rintro ⟨u,hu⟩
    let w : Fin (k+1) → ℤ := Fin.cons n u
    let v (j : Bool × Fin (k+1)) := if j.1 then max (w j.2) 0 else max (-w j.2) 0
    have hv (j) : v (true,j) - v (false,j) = w j := by simp [v]
    refine ⟨v, fun j => by unfold v; split <;> omega, ?_⟩
    simp only [Option.elim_some,hv]
    exact ⟨hu,by simp [w]⟩
  · rintro ⟨v,_,hv,he⟩
    let w (j : Fin (k+1)) := v (true,j) - v (false,j)
    have he' : n = w 0 := code_inj _ _ he
    have eq : (Fin.cons n (fun i : Fin k => w i.succ) : Fin (k+1) → ℤ) = w := by
      funext j
      cases j using Fin.cases with
      | zero => simpa using he'
      | succ i => simp
    refine ⟨fun i => w i.succ, ?_⟩
    change eval (Fin.cons n (fun i : Fin k => w i.succ)) P = 0
    rw [eq]
    exact hv

/-- Compile independent sign certificates into one polynomial. Each coordinate
uses its own disjoint block. The base witness and every sign certificate are unique. -/
theorem compile_signs {S : Set ℤ} {l : ℕ} (Q : MvPolynomial (Option (Fin l)) ℤ)
    (hq : ∀ n : ℤ,
      let W := {v : Fin l → ℤ | (∀ j, 0 ≤ v j) ∧ eval (fun o => o.elim ((3*n+1)^2) v) Q = 0}
      (n ∈ S ↔ W.Nonempty) ∧ W.Subsingleton)
    (sign : representedWithBound {n : ℤ | 0 ≤ n} 1) :
    representedWithBound S 1 := by
  classical
  obtain ⟨k,P,hp⟩ := sign
  let I := Fin l ⊕ (Fin l × Fin k)
  let e := Fintype.equivFin I
  let N := Fintype.card I
  let a (j : Fin l) := (e (Sum.inl j)).succ
  let b (j : Fin l) (i : Fin k) := (e (Sum.inr (j,i))).succ
  let f (o : Option (Fin l)) : MvPolynomial (Fin (N+1)) ℤ :=
    o.elim ((3*X 0+1)^2) (fun j => X (a j))
  let g (j : Fin l) : Fin (k+1) → Fin (N+1) := Fin.cons (a j) (b j)
  let R := (bind₁ f Q)^2 + ∑ j, (rename (g j) P)^2
  let u (w : Fin N → ℤ) (j : Fin l) := w (e (Sum.inl j))
  let c (w : Fin N → ℤ) (j : Fin l) (i : Fin k) := w (e (Sum.inr (j,i)))
  refine ⟨N,R,?_⟩
  intro n
  let W := {v : Fin l → ℤ | (∀ j, 0 ≤ v j) ∧ eval (fun o => o.elim ((3*n+1)^2) v) Q = 0}
  have hh : (n ∈ S ↔ W.Nonempty) ∧ W.Subsingleton := hq n
  have spec (w : Fin N → ℤ) : w ∈ witnesses R n ↔
      u w ∈ W ∧ ∀ j, c w j ∈ witnesses P (u w j) := by
    let t : Fin (N+1) → ℤ := Fin.cons n w
    have ef : (fun o => eval t (f o)) = (fun o : Option (Fin l) => o.elim ((3*n+1)^2) (u w)) := by
      funext o
      cases o <;> simp [f,t,u,a]
    have eg (j : Fin l) : t ∘ g j = Fin.cons (u w j) (c w j) := by
      funext i
      cases i using Fin.cases <;> simp [g,t,a,b,u,c]
    change eval t R = 0 ↔ _
    simp only [R,map_add,map_pow,map_sum,subst_eval,ef,eval_rename,eg]
    let z (j : Fin l) := eval (Fin.cons (u w j) (c w j)) P
    have nn : 0 ≤ ∑ j, (z j)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have eq : (∑ j, (z j)^2) = 0 ↔ ∀ j, c w j ∈ witnesses P (u w j) := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
      simp [witnesses,z]
    let y := eval (fun o : Option (Fin l) => o.elim ((3*n+1)^2) (u w)) Q
    change y^2 + (∑ j, (z j)^2) = 0 ↔ _
    constructor
    · intro ht
      have hz := eq.mp (by nlinarith [sq_nonneg y])
      exact ⟨⟨fun j => (hp _).1.mpr ⟨_,hz j⟩,show y = 0 by nlinarith⟩,hz⟩
    · rintro ⟨⟨_,hy⟩,hz⟩
      change y = 0 at hy
      rw [hy,eq.mpr hz]
      norm_num
  constructor
  · rw [hh.1]
    constructor
    · rintro ⟨v,hv⟩
      have ex : ∀ j, ∃ t, t ∈ witnesses P (v j) := fun j => (hp _).1.mp (hv.1 j)
      choose cert hcert using ex
      let w (i : Fin N) := Sum.elim v (fun p => cert p.1 p.2) (e.symm i)
      have huw : u w = v := by funext j; simp [u,w]
      have hcw : c w = cert := by funext j i; simp [c,w]
      refine ⟨w,(spec w).mpr ?_⟩
      rw [huw,hcw]
      exact ⟨hv,hcert⟩
    · rintro ⟨w,hw⟩
      exact ⟨_,((spec w).mp hw).1⟩
  · rw [Nat.cast_one, Set.encard_le_one_iff_subsingleton]
    intro w hw v hv
    obtain ⟨huw,hcw⟩ := (spec w).mp hw
    obtain ⟨huv,hcv⟩ := (spec v).mp hv
    have eu : u w = u v := hh.2 huw huv
    rw [eu] at hcw
    have ec (j) : c w j = c v j := by
      have h := (hp (u v j)).2
      rw [Nat.cast_one, Set.encard_le_one_iff_subsingleton] at h
      exact h (hcw j) (hcv j)
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    rcases j with j|⟨j,r⟩
    · exact congrFun eu j
    · exact congrFun (ec j) r

/-- The natural-number single-fold theorem, restricted to a polynomial
projection with one free parameter. All variables here are nonnegative. -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ R : MvPolynomial (Option (Bool × Fin (k+1))) ℤ,
    ∃ (l : ℕ) (Q : MvPolynomial (Option (Fin l)) ℤ), ∀ m : ℤ, 0 ≤ m →
      let W := {v : Fin l → ℤ | (∀ j, 0 ≤ v j) ∧ eval (fun o => o.elim m v) Q = 0}
      ((∃ v : Bool × Fin (k+1) → ℤ, (∀ j, 0 ≤ v j) ∧ eval (fun o => o.elim m v) R = 0)
        ↔ W.Nonempty) ∧ W.Subsingleton

/-- The missing integer sign predicate with unique certificates. This
strengthens the sibling's boundedness question. -/
def H2 : Prop := representedWithBound {n : ℤ | 0 ≤ n} 1

theorem main : H1 → H2 → OMA.R_mo_391774_R1.H1 := by
  intro natural sign S
  constructor
  · rintro ⟨_,k,P,hp⟩
    obtain ⟨R,hr⟩ := encode P
    obtain ⟨l,Q,hq⟩ := natural k R
    apply compile_signs Q _ sign
    intro n
    have hh := hq ((3*n+1)^2) (sq_nonneg _)
    exact ⟨((hp n).1.trans (hr n)).trans hh.1,hh.2⟩
  · exact fun h => ⟨1,h⟩

end OMA.R_mo_391774_R1_H1_R1
