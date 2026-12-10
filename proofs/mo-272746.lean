import OMAStatements.S_mo_272746
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Nat

open OMA.S_mo_272746

namespace OMA.P_mo_272746

theorem natInj : Inj Nat Cantor := by
  refine ⟨fun n k => decide (k = n), ?_⟩
  intro a b h
  have hh := congrFun h a
  simpa using hh.symm

theorem notSurj : ¬ Surj Nat Cantor := by
  rintro ⟨f, hf⟩
  obtain ⟨n, hn⟩ := hf (fun n => !(f n n))
  have h := congrFun hn n
  change f n n = !(f n n) at h
  cases hfn : f n n <;> rw [hfn] at h <;> contradiction

theorem noInterm (h : NoIntermSurjCH) : RathjenCH := by
  classical
  intro A hA
  obtain ⟨a, ha⟩ := hA
  rcases finite_or_infinite {x : Cantor // A x} with hfin | hinf
  · obtain ⟨n, ⟨e⟩⟩ := finite_iff_exists_equiv_fin.mp hfin
    left
    refine ⟨fun k => if hk : k < n then e.symm ⟨k, hk⟩ else ⟨a, ha⟩, ?_⟩
    intro x
    refine ⟨(e x).val, ?_⟩
    simp [dite_cond_eq_true, (e x).isLt]
  · exact h A ⟨Infinite.natEmbedding _, (Infinite.natEmbedding _).injective⟩

theorem equivToNoInterm (h : EquivCH) : NoIntermSurjCH := by
  intro A ha
  rcases h A ha with h1 | h2
  · obtain ⟨e⟩ := h1
    exact Or.inl ⟨e.symm, e.symm.surjective⟩
  · obtain ⟨e⟩ := h2
    exact Or.inr ⟨e, e.surjective⟩

theorem cardCH (p : PartitionPrincipleCantor) (h : RathjenCH) : CardCH_Inj := by
  rintro A ⟨f, hf⟩
  rcases h A ⟨(f 0).val, (f 0).property⟩ with hs | hs
  · exact Or.inl ((p A).1 hs)
  · exact Or.inr ((p A).2 hs)

def trivIn : Z4Hom z4Nat z4Triv where
  toFun n := ⟨Sum.inl (Sum.inl n), True.intro⟩
  map_act _ _ := rfl

def trivOut : Z4Hom z4Triv z4Nat where
  toFun
    | ⟨Sum.inl (Sum.inl n), _⟩ => n
    | ⟨Sum.inl (Sum.inr _), h⟩ => False.elim h
    | ⟨Sum.inr _, h⟩ => False.elim h
  map_act g x := by
    rcases x with ⟨(n|b)|p, h⟩
    · rfl
    · exact False.elim h
    · exact False.elim h

theorem trivRight : Function.RightInverse trivIn.toFun trivOut.toFun := by
  intro n
  rfl

theorem trivLeft : Function.LeftInverse trivIn.toFun trivOut.toFun := by
  rintro ⟨(n|b)|p, h⟩
  · rfl
  · exact False.elim h
  · exact False.elim h

def intermIn : Z4Hom z4Nat z4Interm where
  toFun n := ⟨Sum.inl (Sum.inl n), True.intro⟩
  map_act _ _ := rfl

def intermOut : Z4Hom z4Interm z4Space where
  toFun
    | ⟨Sum.inl (Sum.inl n), _⟩ => Sum.inl (Sum.inl n)
    | ⟨Sum.inl (Sum.inr _), h⟩ => False.elim h
    | ⟨Sum.inr (0, k), _⟩ => Sum.inl (Sum.inr ⟨k.val % 2, by omega⟩)
    | ⟨Sum.inr (n+1, k), _⟩ => Sum.inr (n, k)
  map_act g x := by
    rcases x with ⟨(n|b)|⟨n,k⟩, h⟩
    · rfl
    · exact False.elim h
    · cases n with
      | zero =>
        apply congrArg (fun b : Fin 2 => Sum.inl (Sum.inr b))
        apply Fin.ext
        change ((g.val + k.val) % 4) % 2 = (g.val + k.val % 2) % 2
        omega
      | succ n => rfl

theorem intermSurj : Function.Surjective intermOut.toFun := by
  rintro ((n|b)|⟨n,k⟩)
  · exact ⟨⟨Sum.inl (Sum.inl n), True.intro⟩, rfl⟩
  · refine ⟨⟨Sum.inr (0, ⟨b.val, by omega⟩), True.intro⟩, ?_⟩
    apply congrArg (fun b : Fin 2 => Sum.inl (Sum.inr b))
    apply Fin.ext
    change b.val % 2 = b.val
    omega
  · exact ⟨⟨Sum.inr (n+1,k), True.intro⟩, rfl⟩

theorem noIntermNat : ¬ Z4Inj z4Interm z4Nat := by
  rintro ⟨f, hf⟩
  let x : z4Interm.carrier := ⟨Sum.inr (0, 0), True.intro⟩
  have he := hf (f.map_act 1 x)
  change (⟨Sum.inr (0, (1 : Fin 4)), True.intro⟩ : z4Interm.carrier) = x at he
  have hn : (1 : Fin 4) = 0 := by
    have he' := congrArg Subtype.val he
    change (Sum.inr (0, (1 : Fin 4)) : z4Space.carrier) = Sum.inr (0, 0) at he'
    exact congrArg Prod.snd (Sum.inr.inj he')
  exact (by decide : (1 : Fin 4) ≠ 0) hn

theorem fixedInterm (x : z4Interm.carrier) (h : z4Interm.act 2 x = x) :
    z4Interm.act 1 x = x := by
  rcases x with ⟨(n|b)|⟨n,k⟩, hk⟩
  · rfl
  · exact False.elim hk
  · exfalso
    have he := congrArg Subtype.val h
    change Sum.inr (n, (⟨(2 + k.val) % 4, by omega⟩ : Fin 4)) =
      (Sum.inr (n,k) : z4Space.carrier) at he
    have he' := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj he)).2
    change (2 + k.val) % 4 = k.val at he'
    omega

theorem noSpaceInterm : ¬ Z4Inj z4Space z4Interm := by
  rintro ⟨f, hf⟩
  let x : z4Space.carrier := Sum.inl (Sum.inr 0)
  have hh : z4Interm.act 2 (f.toFun x) = f.toFun x := (f.map_act 2 x).symm
  have he := hf ((f.map_act 1 x).trans (fixedInterm _ hh))
  change (Sum.inl (Sum.inr (1 : Fin 2)) : z4Space.carrier) = x at he
  have hn : (1 : Fin 2) = 0 := by
    simpa [x] using he
  exact (by decide : (1 : Fin 2) ≠ 0) hn

end OMA.P_mo_272746

open OMA.P_mo_272746

theorem OMA.solution : type_of% @OMA.S_mo_272746.main := by
  refine ⟨⟨natInj, notSurj, ?_, ?_⟩, ⟨noInterm, fun h => noInterm (equivToNoInterm h)⟩,
    ⟨cardCH, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ⟨?_, noIntermNat, ⟨intermOut, intermSurj⟩, noSpaceInterm⟩⟩⟩
  · rintro ⟨e⟩
    exact notSurj ⟨e.symm, e.symm.surjective⟩
  · exact ⟨(Equiv.arrowCongr Equiv.natSumNatEquivNat.symm (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow Nat Nat Bool)⟩
  · rintro p h ⟨A, ha, hn, hc⟩
    exact (cardCH p h A ha).elim hn hc
  · intro p cb
    refine ⟨?_, fun h => noInterm (equivToNoInterm h)⟩
    intro h A ha
    exact (cardCH p h A ha).elim (fun hn => Or.inl ((cb A).1 ha hn))
      (fun hc => Or.inr ((cb A).2 hc))
  · exact ⟨trivIn, trivRight.injective⟩
  · exact ⟨trivOut, trivLeft.injective⟩
  · exact ⟨trivIn, trivLeft.surjective⟩
  · refine ⟨intermIn, ?_⟩
    intro a b h
    exact Sum.inl.inj (Sum.inl.inj (congrArg Subtype.val h))
