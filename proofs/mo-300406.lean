import OMAStatements.S_mo_300406
import Mathlib

/-!
# The two-factor criterion and an equal-degree construction

Extract a permutation from the determinant, with a separate test for
the exceptional automorphisms in characteristic three. To construct
the isomorphism in the common scalar case, precompose the proposed
matrix by an upper triangular isogeny. The result is lower triangular.
Their finite kernels have the same cardinality, so cancellation gives
a bijection on geometric points.
-/

namespace OMA.P300406
open OMA.S_mo_300406 Matrix

lemma matchSlots {K : Type} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (h : M.det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin 2), ∀ i, M (σ i) i ≠ 0 := by
  rw [det_fin_two] at h
  by_cases hd : M 0 0 * M 1 1 = 0
  · rw [hd,zero_sub,neg_ne_zero] at h
    refine ⟨Equiv.swap 0 1,?_⟩
    intro i
    fin_cases i
    · simpa using right_ne_zero_of_mul h
    · simpa using left_ne_zero_of_mul h
  · refine ⟨Equiv.refl _,?_⟩
    intro i
    fin_cases i
    · exact left_ne_zero_of_mul hd
    · exact right_ne_zero_of_mul hd

lemma classify (K : Type) [Field K] (a b : Fin 2 → ℤ) (x y : Fin 2 → K) :
    test a b x y ↔ criterion a b x y := by
  classical
  constructor
  · rintro ⟨M,hm,h⟩
    obtain ⟨σ,hσ⟩ := matchSlots M hm
    have tr (i : Fin 2) := (h i _ (hσ i)).1
    by_cases he : central (a 0) ∧ a 0 = a 1
    · have hconst (i : Fin 2) : a 0 = a i := by
        fin_cases i
        · rfl
        · exact he.2
      have both (j) : a 0 = b j := by
        obtain ⟨i,rfl⟩ := σ.surjective j
        exact (hconst i).trans (tr i)
      exact Or.inl ⟨he.1,he.2,both 0,both 1⟩
    · refine Or.inr ⟨σ, fun i => ⟨tr i, ?_⟩⟩
      rcases (h i _ (hσ i)).2 with h|h
      · have hi : a i = a 0 := by fin_cases i; rfl; exact h.2.symm
        exact (he ⟨hi ▸ h.1,h.2⟩).elim
      · rw [mul_comm (y _)] at h
        exact mul_left_cancel₀ (hσ i) h
  · rintro (⟨hc,ha,hb,hd⟩|⟨σ,hσ⟩)
    · refine ⟨1, by simp, ?_⟩
      intro i j _
      fin_cases i <;> fin_cases j <;> simp [← ha,← hb,← hd,hc]
    · let M : Matrix (Fin 2) (Fin 2) K := Matrix.of fun j i => if σ i = j then 1 else 0
      refine ⟨M, ?_, ?_⟩
      · have he := σ.injective.ne (by decide : (0 : Fin 2) ≠ 1)
        have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
        have h1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
        rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;> simp_all [M,Matrix.det_fin_two]
      · intro i j hj
        by_cases he : σ i = j
        · subst j
          exact ⟨(hσ i).1, Or.inr (by rw [(hσ i).2,mul_comm])⟩
        · exact (hj (by simp [M,he])).elim

set_option maxRecDepth 2500 in
lemma auto : ∀ s t : Aut3, ¬central3 s → ¬central3 t →
      ((∃ h, compose3 h s = compose3 t h) ↔ s.1 = t.1) := by
  unfold central3
  decide +kernel

end OMA.P300406

namespace OMA.P300406
open OMA.S_mo_300406

variable {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]

lemma lower (f : A →+ C) (g : B →+ D) (h : A → D) {m n : ℕ}
    (hf : size f m) (hg : size g n) :
    let t := fun p : A × B => (f p.1,h p.1 + g p.2)
    Function.Surjective t ∧ Finite {x // t x = 0} ∧ Nat.card {x // t x = 0} = m*n := by
  classical
  intro t
  obtain ⟨sf,ff,cf⟩ := hf
  obtain ⟨sg,fg,cg⟩ := hg
  choose r hr using sg
  have surj : Function.Surjective t := by
    rintro ⟨a,b⟩
    obtain ⟨x,hx⟩ := sf a
    exact ⟨(x,r (b-h x)),by simp [t,hx,hr]⟩
  let e : (f.ker × g.ker) ≃ {x // t x = 0} :=
    { toFun := fun p =>
        ⟨(p.1.val,p.2.val - r (h p.1.val)),by
          have hx : f p.1.val = 0 := p.1.property
          have hy : g p.2.val = 0 := p.2.property
          simp [t,map_sub,hx,hy,hr]⟩
      invFun := fun p =>
        (⟨p.val.1,congrArg Prod.fst p.property⟩,
         ⟨p.val.2 + r (h p.val.1),by
           have he : h p.val.1 + g p.val.2 = 0 := congrArg Prod.snd p.property
           rw [AddMonoidHom.mem_ker,map_add,hr,add_comm]
           exact he⟩)
      left_inv := by rintro ⟨x,y⟩; simp
      right_inv := by intro x; simp }
  let _ : Finite f.ker := ff
  let _ : Finite g.ker := fg
  exact ⟨surj,Finite.of_equiv _ e,by rw [← Nat.card_congr e,Nat.card_prod,cf,cg]⟩

lemma upper (f : A →+ C) (g : B →+ D) (h : B → C) {m n : ℕ}
    (hf : size f m) (hg : size g n) :
    let t := fun p : A × B => (f p.1 + h p.2,g p.2)
    Function.Surjective t ∧ Finite {x // t x = 0} ∧ Nat.card {x // t x = 0} = n*m := by
  intro t
  obtain ⟨sf,ff,cf⟩ := lower g f h hg hf
  let e : {x : A × B // t x = 0} ≃
      {y : B × A // (g y.1,h y.1 + f y.2) = (0:D × C)} :=
    { toFun := fun x => ⟨x.val.swap,by
        simpa [t,add_comm] using congrArg Prod.swap x.property⟩
      invFun := fun x => ⟨x.val.swap,by
        simpa [t,add_comm] using congrArg Prod.swap x.property⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  let _ : Finite {y : B × A // (g y.1,h y.1 + f y.2) = (0:D × C)} := ff
  refine ⟨?_,Finite.of_equiv _ e.symm,(Nat.card_congr e).trans cf⟩
  intro y
  obtain ⟨x,hx⟩ := sf y.swap
  exact ⟨x.swap, by simpa [t,add_comm] using congrArg Prod.swap hx⟩

end OMA.P300406

namespace OMA.P300406

lemma cancel {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (P : C → A) (M : A →+ B) (Q : C → B) (hp : Function.Surjective P)
    (hq : Function.Surjective Q) (hfin : Finite {x // Q x = 0})
    (hc : Nat.card {x // P x = 0} = Nat.card {x // Q x = 0})
    (he : ∀ c, M (P c) = Q c) : Function.Bijective M := by
  let e : {x // P x = 0} → {x // Q x = 0} := fun x => ⟨x.val,
    by rw [← he,x.property,map_zero]⟩
  let _ := hfin
  have hs : Function.Bijective e := (Nat.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => Subtype.ext (congrArg (fun j : {x // Q x = 0} => j.val) h), hc⟩
  constructor
  · intro a b h
    obtain ⟨x,hx⟩ := hp (a-b)
    have hz : Q x = 0 := by rw [← he,hx,map_sub,h,sub_self]
    obtain ⟨y,hy⟩ := hs.2 ⟨x,hz⟩
    have heq : y.val = x := congrArg Subtype.val hy
    exact sub_eq_zero.mp (hx.symm.trans (heq ▸ y.property))
  · intro b
    obtain ⟨c,hc⟩ := hq b
    exact ⟨P c,(he c).trans hc⟩

end OMA.P300406

open OMA.P300406

theorem OMA.solution : type_of% @OMA.S_mo_300406.main := by
  refine ⟨classify,auto,?_⟩
  intro A B C D _ _ _ _ n u h k v w z hh hk hb hc hu hz
  let P := fun q : C × B => (h q.1 + -h (w q.2), n • q.2)
  let M := (u.coprod w).prod (v.coprod z)
  let Q := fun q : C × B => (n • q.1, v (h q.1) + k q.2)
  obtain ⟨sp,_,cp⟩ := upper h _ (fun b => -h (w b)) hh hb
  obtain ⟨sq,fq,cq⟩ := lower _ k (fun c => v (h c)) hc hk
  apply OMA.P300406.cancel P M Q sp sq fq (cp.trans cq.symm)
  rintro ⟨c,b⟩
  dsimp [P,M,Q]
  simp only [map_add,map_neg,map_nsmul,hu,hz]
  ext <;> abel_nf
