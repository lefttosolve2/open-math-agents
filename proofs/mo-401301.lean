import OMAStatements.S_mo_401301

namespace Counter401301

open OMA.S_mo_401301 Finset Matrix

variable {p : ℕ} [Fact p.Prime]

private abbrev V (p : ℕ) := ZMod p → ZMod p
private abbrev Pair (p : ℕ) := ZMod p × ZMod p
private abbrev NZ (p : ℕ) := {s : Pair p // s ≠ 0}
private abbrev NC (p : ℕ) := {v : V p // ¬ ∃ a, v = fun _ => a}

private def coord (g : Wreath p) (i : ZMod p) := (g.left (Multiplicative.ofAdd i)).toAdd
private def step (g : Wreath p) := g.right.toAdd
private def groupEquiv (p : ℕ) : V p × ZMod p ≃ Wreath p where
  toFun := fun s => ⟨fun i => Multiplicative.ofAdd (s.1 i.toAdd),Multiplicative.ofAdd s.2⟩
  invFun := fun g => (coord g,step g)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma coord_mul (g h : Wreath p) (i : ZMod p) :
    coord (g*h) i = coord g i + coord h (i-step g) := by
  change _ + coord h (-step g + i) = _
  rw [sub_eq_neg_add]
  rfl

private def dot (v h : V p) := ∑ j, v j * h j

private def shift (v : V p) (t : ZMod p) : V p := fun j => v (j+t)

private lemma add_shift_sum (f : ZMod p → ZMod p) (t : ZMod p) :
    (∑ j, f (j+t)) = ∑ j,f j := Equiv.sum_comp (Equiv.addRight t) f

private lemma dot_mul (v : V p) (g h : Wreath p) (i : ZMod p) :
    dot (shift v (-i)) (coord (g*h)) =
    dot (shift v (-i)) (coord g) + dot (shift v (-(i-step g))) (coord h) := by
  unfold dot shift
  simp_rw [coord_mul,mul_add,Finset.sum_add_distrib]
  congr 1
  rw [← add_shift_sum (fun j => v (j + -(i-step g))*coord h j) (-step g)]
  apply sum_congr rfl
  intro j _
  rw [show j+-step g+ -(i-step g) = j+-i by abel,sub_eq_add_neg]

variable {K L : Type} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

private noncomputable def scalarRep (ψ : AddChar (ZMod p) L) (s : Pair p) :
    Wreath p →* L where
  toFun := fun g => ψ (s.1*(∑ j,coord g j) + s.2*step g)
  map_one' := by change ψ (s.1*(∑ _ : ZMod p,(0:ZMod p)) + s.2*0) = 1; simp
  map_mul' g h := by
    change ψ (s.1*(∑ j,coord (g*h) j)+s.2*(step g+step h)) = _
    simp_rw [coord_mul,Finset.sum_add_distrib,sub_eq_add_neg,add_shift_sum]
    rw [show s.1*((∑ j,coord g j)+(∑ j,coord h j))+s.2*(step g+step h) =
      (s.1*(∑ j,coord g j)+s.2*step g)+(s.1*(∑ j,coord h j)+s.2*step h) by ring, AddChar.map_add_eq_mul]

private noncomputable def matRep (ψ : AddChar (ZMod p) L) (v : V p) :
    Wreath p →* Matrix (ZMod p) (ZMod p) L where
  toFun := fun g i j => if j = i-step g then ψ (dot (shift v (-i)) (coord g)) else 0
  map_one' := by
    ext i j
    change (if j = i-0 then ψ (∑ k,v (k+-i)*0) else 0) = _
    simp [Matrix.one_apply,eq_comm]
  map_mul' g h := by
    ext i j
    change (if j = i-(step g+step h) then ψ (dot (shift v (-i)) (coord (g*h))) else 0) =
      ∑ k,(if k=i-step g then ψ (dot (shift v (-i)) (coord g)) else 0)*
        (if j=k-step h then ψ (dot (shift v (-k)) (coord h)) else 0)
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq', Finset.mem_univ,if_true]
    rw [dot_mul,AddChar.map_add_eq_mul,show i-(step g+step h) = i-step g-step h by abel]
    split <;> simp_all

private lemma transversals (H X : Type) [Group H] [MulAction H X] [Finite H] [Finite X]
    (free : ∀ (x : X) (h : H), h • x = x → h = 1) :
    let m := Nat.card X / Nat.card H
    m * Nat.card H = Nat.card X ∧ ∃ f : Fin m → X, ∀ x : X, ∃ i, ∃ h : H, h • f i = x := by
  classical
  let O := MulAction.orbitRel.Quotient H X
  have hs (x : X) : MulAction.stabilizer H x = ⊥ := by
    apply le_antisymm _ bot_le
    intro h hh
    exact Subgroup.mem_bot.mpr (free x h hh)
  let e := MulAction.selfEquivOrbitsQuotientProd hs
  have card : Nat.card X = Nat.card O * Nat.card H := (Nat.card_congr e).trans (Nat.card_prod _ _)
  have eq : Nat.card X / Nat.card H = Nat.card O := by rw [card,Nat.mul_div_cancel _ Nat.card_pos]
  dsimp only
  rw [eq]
  refine ⟨card.symm,?_⟩
  let φ : Fin (Nat.card O) ≃ O := (Finite.equivFin O).symm
  refine ⟨fun i => (φ i).out, fun x => ?_⟩
  let o : O := Quotient.mk'' x
  have hh : MulAction.orbitRel H X x o.out := by
    apply Quotient.exact'
    exact (Quotient.out_eq' o).symm
  obtain ⟨g,hg⟩ := hh
  exact ⟨φ.symm o,g,by simpa using hg⟩

private abbrev U {p : ℕ} (u : (ZMod p)ˣ) := Subgroup.zpowers u
private abbrev ZH {p : ℕ} (u : (ZMod p)ˣ) := U u × Multiplicative (ZMod p)

private def mult {u : (ZMod p)ˣ} (s : U u) : ZMod p := (s.val : ZMod p)

private instance (u : (ZMod p)ˣ) : MulAction (U u) (NZ p) where
  smul g s := ⟨(mult g*s.val.1,mult g*s.val.2), by
    have hn : mult g ≠ 0 := Units.ne_zero _
    intro h
    apply s.property
    exact Prod.ext (by simpa [hn] using congrArg Prod.fst h) (by simpa [hn] using congrArg Prod.snd h)⟩
  one_smul s := by apply Subtype.ext; change (1*s.val.1,1*s.val.2) = s.val; simp
  mul_smul g h s := by
    apply Subtype.ext
    change (mult g*mult h*s.val.1,mult g*mult h*s.val.2) = (mult g*(mult h*s.val.1),mult g*(mult h*s.val.2))
    simp [mul_assoc]

private instance (u : (ZMod p)ˣ) : MulAction (ZH u) (NC p) where
  smul g v := ⟨fun j => mult g.1*v.val (j+g.2.toAdd), by
    rintro ⟨a,h⟩
    apply v.property
    refine ⟨a/mult g.1,funext fun j => (eq_div_iff (Units.ne_zero _)).mpr ?_⟩
    have H := congrFun h (j-g.2.toAdd)
    simpa [mult,mul_comm] using H⟩
  one_smul v := by apply Subtype.ext; funext i; change 1*v.val (i+0) = _; simp
  mul_smul g h v := by
    apply Subtype.ext
    funext i
    change mult g.1*mult h.1*v.val (i+(g.2.toAdd+h.2.toAdd)) =
      mult g.1*(mult h.1*v.val (i+g.2.toAdd+h.2.toAdd))
    rw [add_assoc,mul_assoc]

private lemma freeNZ {u : (ZMod p)ˣ} (s : NZ p) (g : U u) (hg : g • s = s) : g = 1 := by
  have h := congrArg Subtype.val hg
  change (mult g*s.val.1,mult g*s.val.2) = s.val at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h1 h2
  apply Subtype.ext
  apply Units.ext
  change mult g = 1
  by_contra hne
  apply s.property
  apply Prod.ext
  · exact (mul_eq_zero.mp (show (mult g-1)*s.val.1 = 0 by linear_combination h1)).resolve_left (sub_ne_zero.mpr hne)
  · exact (mul_eq_zero.mp (show (mult g-1)*s.val.2 = 0 by linear_combination h2)).resolve_left (sub_ne_zero.mpr hne)

private lemma freeNC {u : (ZMod p)ˣ} (v : NC p) (g : ZH u) (hg : g • v = v) : g = 1 := by
  let c := mult g.1
  let t := g.2.toAdd
  have h (i : ZMod p) : c*v.val (i+t) = v.val i := congrFun (congrArg Subtype.val hg) i
  have iter (k : ℕ) (i : ZMod p) : c^k*v.val (i+(k:ZMod p)*t) = v.val i := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,show i+(k*t+t) = (i+t)+k*t by abel,pow_succ',mul_assoc,ih,h]
  have hc : c = 1 := by
    by_contra hne
    apply v.property
    refine ⟨0,funext fun i => ?_⟩
    have hh := iter p i
    simp only [ZMod.natCast_self,zero_mul,add_zero,ZMod.pow_card] at hh
    exact (mul_eq_zero.mp (show (c-1)*v.val i = 0 by linear_combination hh)).resolve_left (sub_ne_zero.mpr hne)
  have ht : t = 0 := by
    by_contra hne
    apply v.property
    refine ⟨v.val 0,funext fun i => ?_⟩
    have hh := iter (i/t).val 0
    simpa [hc,div_mul_cancel₀ _ hne] using hh
  apply Prod.ext
  · exact Subtype.ext (Units.ext hc)
  · exact ht

private lemma cardNZ : Nat.card (NZ p) = p^2-1 := by
  classical
  rw [Nat.card_eq_fintype_card]
  change Fintype.card {s : Pair p // s ≠ 0} = _
  simp [Fintype.card_subtype_compl,Pair,pow_two,ZMod.card]

private lemma cardNC : Nat.card (NC p) = p^p-p := by
  classical
  let Z := ZMod p
  let C := {v : V p // ∃ a, v = fun _ => a}
  let e : C ≃ Z :=
    { toFun := fun v => v.val 0
      invFun := fun a => ⟨fun _ => a,a,rfl⟩
      left_inv := by rintro ⟨v,a,rfl⟩; rfl
      right_inv := fun _ => rfl }
  have he : Fintype.card C = p := (Fintype.card_congr e).trans (ZMod.card _)
  letI : Fintype (NC p) := inferInstanceAs (Fintype {v : V p // ¬ ∃ a, v = fun _ => a})
  rw [Nat.card_eq_fintype_card]
  change Fintype.card {v : V p // ¬ ∃ a, v = fun _ => a} = _
  rw [Fintype.card_subtype_compl,show Fintype.card {v : V p // ∃ a, v = fun _ => a} = p from he]
  simp [V,ZMod.card]

private lemma primitive (hc : (Fintype.card K).Coprime p)
    (hL : Fintype.card L = Fintype.card K ^ orderOf (ZMod.unitOfCoprime _ hc)) :
    ∃ ψ : AddChar (ZMod p) L, Function.Injective ψ := by
  classical
  let u := ZMod.unitOfCoprime _ hc
  have hp := congrArg Units.val (pow_orderOf_eq_one u)
  have he : ((Fintype.card K ^ orderOf u : ℕ) : ZMod p) = (1:ℕ) := by
    simpa only [Units.val_pow_eq_pow_val,Units.val_one,Nat.cast_pow,Nat.cast_one,ZMod.coe_unitOfCoprime,u] using hp
  have hd : p ∣ Fintype.card L - 1 := by
    rw [hL]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ Fintype.card_pos)).mp
      ((ZMod.natCast_eq_natCast_iff ..).mp he).symm
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Lˣ)
  have hdiv : p ∣ orderOf g := by rw [hg,Nat.card_eq_fintype_card,Fintype.card_units]; exact hd
  let z := g^(orderOf g/p)
  have hz : IsPrimitiveRoot (z:L) p := IsPrimitiveRoot.iff_orderOf.mpr (by
    rw [orderOf_units]
    exact orderOf_pow_orderOf_div (orderOf_pos g).ne' hdiv)
  refine ⟨AddChar.zmodChar p hz.pow_eq_one,fun a b h => ?_⟩
  exact ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)

private lemma detect {X T : Type} [Fintype X] [Monoid T] (χ : X → T →* L)
    (hi : Function.Injective χ) (a : X → L) (h : ∀ t, ∑ i, a i*χ i t = 0) :
    ∀ i, a i = 0 := by
  apply Fintype.linearIndependent_iff.mp ((linearIndependent_monoidHom T L).comp χ hi) a
  ext t
  simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h t

private def vecChar (ψ : AddChar (ZMod p) L) (v : V p) : Multiplicative (V p) →* L where
  toFun := fun w => ψ (dot w.toAdd v)
  map_one' := by simp [dot]
  map_mul' x y := by
    change ψ (∑ j,(x.toAdd j+y.toAdd j)*v j) = _
    simp [add_mul,Finset.sum_add_distrib,dot,AddChar.map_add_eq_mul]

private lemma sepV (ψ : AddChar (ZMod p) L) (hi : Function.Injective ψ) (a : V p → L)
    (he : ∀ w, ∑ v,a v*ψ (dot w v) = 0) : ∀ v,a v = 0 := by
  apply detect (vecChar ψ) _ a (fun t => he t.toAdd)
  intro v w h
  funext i
  have hh := DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single i (1:ZMod p)))
  apply hi
  simpa [vecChar,dot,Pi.single_apply,ite_mul] using hh

private def oneChar (ψ : AddChar (ZMod p) L) (v : ZMod p) : C p →* L where
  toFun := fun w => ψ (w.toAdd*v)
  map_one' := by change ψ (0*v) = 1; simp
  map_mul' x y := by change ψ ((x.toAdd+y.toAdd)*v) = _; simp [add_mul,AddChar.map_add_eq_mul]

private lemma sepZ (ψ : AddChar (ZMod p) L) (hi : Function.Injective ψ) (a : ZMod p → L)
    (he : ∀ w, ∑ v,a v*ψ (w*v) = 0) : ∀ v,a v = 0 := by
  apply detect (oneChar ψ) _ a (fun t => he t.toAdd)
  intro v w h
  apply hi
  simpa [oneChar] using DFunLike.congr_fun h (Multiplicative.ofAdd (1:ZMod p))

private noncomputable def coeff (x : MonoidAlgebra K (Wreath p)) (v : V p) (t : ZMod p) : L :=
  algebraMap K L (x.coeff (groupEquiv p (v,t)))

private noncomputable def spec (ψ : AddChar (ZMod p) L) (x : MonoidAlgebra K (Wreath p))
    (w : V p) (t : ZMod p) : L := ∑ v, coeff x v t*ψ (dot w v)

private noncomputable def lin (ψ : AddChar (ZMod p) L) (x : MonoidAlgebra K (Wreath p))
    (s : Pair p) := ∑ t,∑ v, coeff x v t*ψ (s.1*(∑ j,v j)+s.2*t)

private lemma scalar_sum (ψ : AddChar (ZMod p) L) (x : MonoidAlgebra K (Wreath p)) (s : Pair p) :
    MonoidAlgebra.lift K L _ (scalarRep ψ s) x = lin ψ x s := by
  classical
  letI := Fintype.ofFinite (Wreath p)
  rw [MonoidAlgebra.lift_apply',Finsupp.sum_fintype _ _ (by simp),← (groupEquiv p).sum_comp,
    Fintype.sum_prod_type,Finset.sum_comm]
  rfl

private lemma mat_entry (ψ : AddChar (ZMod p) L) (x : MonoidAlgebra K (Wreath p))
    (v : V p) (i t : ZMod p) :
    (MonoidAlgebra.lift K (Matrix (ZMod p) (ZMod p) L) _ (matRep ψ v) x) i (i-t) =
      spec ψ x (shift v (-i)) t := by
  classical
  letI := Fintype.ofFinite (Wreath p)
  rw [MonoidAlgebra.lift_apply,Finsupp.sum_fintype _ _ (by simp),← (groupEquiv p).sum_comp,
    Fintype.sum_prod_type]
  simp only [Matrix.sum_apply]
  change (∑ z : V p, ∑ r : ZMod p, x.coeff (groupEquiv p (z,r)) • (if i-t=i-r then ψ (dot (shift v (-i)) z) else 0)) = _
  simp only [Algebra.smul_def]
  change (∑ z : V p, ∑ r : ZMod p, coeff x z r*(if i-t=i-r then ψ (dot (shift v (-i)) z) else 0)) = _
  simp [spec,mul_ite]

private lemma multiple_pow (ψ : AddChar (ZMod p) L) (hc : (Fintype.card K).Coprime p)
    (g : U (ZMod.unitOfCoprime _ hc)) :
    ∃ φ : L →ₐ[K] L, ∀ a : ZMod p, ψ (mult g*a) = φ (ψ a) := by
  obtain ⟨k,hk⟩ := (mem_powers_iff_mem_zpowers.mpr g.property :
    g.val ∈ Submonoid.powers (ZMod.unitOfCoprime _ hc))
  let φ := FiniteField.frobeniusAlgHom K L
  refine ⟨φ^k,fun a => ?_⟩
  have val : mult g = ((Fintype.card K ^ k : ℕ) : ZMod p) := by
    unfold mult
    rw [← hk,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,Nat.cast_pow]
  rw [val,← nsmul_eq_mul,AddChar.map_nsmul_eq_pow]
  change _ = (φ^k) (ψ a)
  rw [AlgHom.coe_pow,show (φ : L → L) = fun x => x^(Fintype.card K) from rfl,pow_iterate]

private lemma lin_closed (ψ : AddChar (ZMod p) L) (x : MonoidAlgebra K (Wreath p))
    (hc : (Fintype.card K).Coprime p) (g : U (ZMod.unitOfCoprime _ hc))
    (s : NZ p) (hz : lin ψ x s.val = 0) : lin ψ x (g • s).val = 0 := by
  obtain ⟨φ,hφ⟩ := multiple_pow ψ hc g
  rw [← map_zero φ,← hz]
  unfold lin
  simp only [map_sum,map_mul,coeff,AlgHom.commutes]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro v _
  congr 1
  change ψ (mult g*s.val.1*(∑ j,v j)+mult g*s.val.2*t) = _
  rw [← hφ]
  congr 1
  ring

private lemma spec_closed (ψ : AddChar (ZMod p) L) (x : MonoidAlgebra K (Wreath p))
    (hc : (Fintype.card K).Coprime p) (g : U (ZMod.unitOfCoprime _ hc))
    (v : V p) (t : ZMod p) (hz : spec ψ x v t = 0) :
    spec ψ x (fun j => mult g*v j) t = 0 := by
  obtain ⟨φ,hφ⟩ := multiple_pow ψ hc g
  rw [← map_zero φ,← hz]
  unfold spec
  simp only [map_sum,map_mul,coeff,AlgHom.commutes]
  apply sum_congr rfl
  intro u _
  congr 1
  rw [← hφ]
  congr 1
  simp [dot,Finset.mul_sum,mul_assoc]

private lemma constant_spec (ψ : AddChar (ZMod p) L) (x : MonoidAlgebra K (Wreath p))
    (a b : ZMod p) : lin ψ x (a,b) = ∑ t, spec ψ x (fun _ => a) t * ψ (b*t) := by
  unfold lin spec dot
  simp only [← Finset.mul_sum,AddChar.map_add_eq_mul,Finset.sum_mul,mul_assoc]

private noncomputable def augHom : MonoidAlgebra K (Wreath p) →ₐ[K] K :=
  MonoidAlgebra.lift K K _ 1

private lemma aug_zero (ψ : AddChar (ZMod p) L) (x : MonoidAlgebra K (Wreath p))
    (hx : augHom x = 0) : lin ψ x 0 = 0 := by
  classical
  letI := Fintype.ofFinite (Wreath p)
  have H := congrArg (algebraMap K L) hx
  unfold augHom at H
  rw [MonoidAlgebra.lift_apply',Finsupp.sum_fintype _ _ (by simp),← (groupEquiv p).sum_comp,
    Fintype.sum_prod_type,Finset.sum_comm] at H
  simpa [lin,coeff] using H

private abbrev Out (L : Type) (K : Type) (p m n : ℕ) :=
  K × (Fin m → L) × (Fin n → Matrix (ZMod p) (ZMod p) L)

private noncomputable def transform {m n : ℕ} (ψ : AddChar (ZMod p) L)
    (f : Fin m → NZ p) (g : Fin n → NC p) :
    MonoidAlgebra K (Wreath p) →ₐ[K] Out L K p m n :=
  augHom.prod ((AlgHom.pi fun i => MonoidAlgebra.lift K L _ (scalarRep ψ (f i).val)).prod
    (AlgHom.pi fun j => MonoidAlgebra.lift K (Matrix (ZMod p) (ZMod p) L) _ (matRep ψ (g j).val)))

private lemma inject {m n : ℕ} (ψ : AddChar (ZMod p) L) (hψ : Function.Injective ψ)
    (hc : (Fintype.card K).Coprime p) (f : Fin m → NZ p) (g : Fin n → NC p)
    (hf : ∀ s : NZ p, ∃ i, ∃ h : U (ZMod.unitOfCoprime _ hc), h • f i = s)
    (hg : ∀ v : NC p, ∃ j, ∃ h : ZH (ZMod.unitOfCoprime _ hc), h • g j = v) :
    Function.Injective (transform (K := K) ψ f g) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hA : augHom x = 0 := congrArg Prod.fst hx
  have hS (i : Fin m) : lin ψ x (f i).val = 0 := by
    rw [← scalar_sum]
    exact congrArg (fun z : Out L K p m n => z.2.1 i) hx
  have hM (j : Fin n) (s t : ZMod p) : spec ψ x (shift (g j).val s) t = 0 := by
    have H := congrArg (fun z : Out L K p m n => z.2.2 j (-s) (-s-t)) hx
    change (MonoidAlgebra.lift K _ _ (matRep ψ (g j).val) x) (-s) (-s-t) = 0 at H
    simpa only [mat_entry,neg_neg] using H
  have allS (s : Pair p) : lin ψ x s = 0 := by
    by_cases hs : s = 0
    · rw [hs]; exact aug_zero ψ x hA
    · obtain ⟨i,h,hh⟩ := hf ⟨s,hs⟩
      have H := lin_closed ψ x hc h (f i) (hS i)
      rw [hh] at H
      exact H
  have allV (v : V p) (t : ZMod p) : spec ψ x v t = 0 := by
    by_cases hv : ∃ a, v = fun _ => a
    · obtain ⟨a,rfl⟩ := hv
      exact sepZ ψ hψ _ (fun b => (constant_spec ψ x a b).symm.trans (allS (a,b))) t
    · obtain ⟨j,h,hh⟩ := hg ⟨v,hv⟩
      have H := spec_closed ψ x hc h.1 (shift (g j).val h.2.toAdd) t (hM j _ t)
      change spec ψ x (h • g j).val t = 0 at H
      rw [hh] at H
      exact H
  have zeroCoeff (z : V p) (t : ZMod p) : coeff (L := L) x z t = 0 :=
    sepV ψ hψ _ (fun v => allV v t) z
  ext y
  obtain ⟨⟨z,t⟩,rfl⟩ := (groupEquiv p).surjective y
  exact (algebraMap K L).injective ((zeroCoeff z t).trans (map_zero _).symm)

private lemma complete (hc : (Fintype.card K).Coprime p)
    (hL : Fintype.card L = Fintype.card K ^ orderOf (ZMod.unitOfCoprime _ hc)) :
    let d := orderOf (ZMod.unitOfCoprime _ hc)
    Nonempty (MonoidAlgebra K (Wreath p) ≃ₐ[K] Out L K p ((p^2-1)/d) ((p^p-p)/(p*d))) := by
  classical
  let u := ZMod.unitOfCoprime _ hc
  let d := orderOf u
  let m := (p^2-1)/d
  let n := (p^p-p)/(p*d)
  change Nonempty (MonoidAlgebra K (Wreath p) ≃ₐ[K] Out L K p m n)
  have cu : Nat.card (U u) = d := Nat.card_zpowers _
  have cp : Nat.card (ZMod p) = p := by simp [Nat.card_eq_fintype_card,ZMod.card]
  have cz : Nat.card (ZH u) = p*d := by
    rw [Nat.card_prod,cu,show Nat.card (Multiplicative (ZMod p)) = p from cp, Nat.mul_comm]
  have small := transversals (U u) (NZ p) freeNZ
  have large := transversals (ZH u) (NC p) freeNC
  dsimp only at small large
  rw [cu,cardNZ] at small
  rw [cz,cardNC] at large
  obtain ⟨hm,f,hf⟩ := small
  obtain ⟨hn,g,hg⟩ := large
  obtain ⟨ψ,hψ⟩ := primitive (L := L) hc hL
  let T := transform (K := K) ψ f g
  refine ⟨AlgEquiv.ofBijective T ((Nat.bijective_iff_injective_and_card T).mpr ⟨inject ψ hψ hc f g hf hg,?_⟩)⟩
  have ppos : 0 < p := Fact.out (p := p.Prime) |>.pos
  have cW : Nat.card (Wreath p) = p^p*p := by
    rw [RegularWreathProduct.card,show Nat.card (C p) = p from cp]
  have cA : Nat.card (MonoidAlgebra K (Wreath p)) = (Fintype.card K)^(p^p*p) := by
    let e := (MonoidAlgebra.coeffEquiv (R := K) (M := Wreath p)).trans Finsupp.equivFunOnFinite
    rw [Nat.card_congr e,Nat.card_fun,cW,Nat.card_eq_fintype_card]
  have cB : Nat.card (Out L K p m n) =
      (Fintype.card K) * (Fintype.card L)^m * ((Fintype.card L)^(p*p))^n := by
    change Nat.card (K × (Fin m → L) × (Fin n → (ZMod p → ZMod p → L))) = _
    simp [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,← pow_mul,mul_assoc]
  rw [cA,cB,hL]
  change (Fintype.card K)^(p^p*p) = Fintype.card K * (Fintype.card K ^ d)^m *
    ((Fintype.card K ^ d)^(p*p))^n
  nth_rw 2 [← pow_one (Fintype.card K)]
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
  congr 1
  have Hm : m*d+1 = p^2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ ppos) ▸ by rw [hm]
  have hp : p ≤ p^p := Nat.le_self_pow (Nat.ne_of_gt ppos) p
  have Hn : n*(p*d)+p = p^p := by change (p^p-p)/(p*d)*(p*d)+p = _; rw [hn,Nat.sub_add_cancel hp]
  calc p^p*p = (n*(p*d)+p)*p := by rw [Hn]
       _ = p^2+d*(p*p)*n := by ring
       _ = _ := by rw [← Hm]; ring

end Counter401301

open OMA.S_mo_401301 in
theorem OMA.solution : type_of% @OMA.S_mo_401301.main := by
  intro p hp K L _ _ _ _ _ h d hL
  exact Counter401301.complete h hL

