import OMAStatements.S_mo_422750
open OMA.S_mo_422750

namespace ToricSpectrum

theorem q0 (v : ZMod 2) : v + v = 0 := by
  revert v
  decide

theorem q1 {N : ℕ} [NeZero N] {β : Type*} {f : ZMod N → β}
    (h : ∀ i, f (i + 1) = f i) (i : ZMod N) : f i = f 0 := by
  have H (k : ℕ) : f (k : ZMod N) = f 0 := by
    induction k with
    | zero => simp
    | succ k ih => simpa [Nat.cast_succ, h] using ih
  simpa using H i.val

theorem q2 {N : ℕ} [NeZero N] (a : Bits N) :
    gradient a = 0 ↔ ∀ p, a p = a (0,0) := by
  constructor
  · intro h p
    have H (x y : ZMod 2) (hxy : x + y = 0) : y = x := by
      calc
        y = x + (x + y) := by rw [← add_assoc, q0, zero_add]
        _ = x := by rw [hxy, add_zero]
    have h₁ (x y : ZMod N) : a (x+1,y) = a (x,y) :=
      H _ _ (congrFun (congrArg Prod.fst h) (x,y))
    have h₂ (x y : ZMod N) : a (x,y+1) = a (x,y) :=
      H _ _ (congrFun (congrArg Prod.snd h) (x,y))
    exact (q1 (f := fun x => a (x,p.2)) (fun x => h₁ x p.2) p.1).trans
      (q1 (f := fun y => a (0,y)) (fun y => h₂ 0 y) p.2)
  · intro h
    apply Prod.ext
    · funext p; change a p + a (p.1+1,p.2) = 0
      rw [h p, h (p.1+1,p.2), q0]
    · funext p; change a p + a (p.1,p.2+1) = 0
      rw [h p, h (p.1,p.2+1), q0]

theorem q3 {N : ℕ} (a : Bits N) : flux (gradient a) = 0 := by
  funext p
  change (a p + a (p.1+1,p.2)) + (a (p.1,p.2+1) + a (p.1+1,p.2+1)) +
    (a p + a (p.1,p.2+1)) + (a (p.1+1,p.2) + a (p.1+1,p.2+1)) = 0
  calc
    _ = (a p + a p) + (a (p.1+1,p.2) + a (p.1+1,p.2)) +
        (a (p.1,p.2+1) + a (p.1,p.2+1)) +
        (a (p.1+1,p.2+1) + a (p.1+1,p.2+1)) := by abel
    _ = _ := by simp [q0]

end ToricSpectrum

namespace ToricSpectrum

variable {N : ℕ} [NeZero N]

abbrev Tail (N : ℕ) := {p : Site N // p ≠ 0}
abbrev q4 (N : ℕ) := Tail N → ZMod 2

def q5 (a : Bits N) : q4 N := fun p => a p.val

def q6 (a : q4 N) : Bits N := fun p => if h : p ≠ 0 then a ⟨p,h⟩ else 0

def q7 : q4 N →ₗ[ZMod 2] Config N where
  toFun a := gradient (q6 a)
  map_add' a b := by
    have he : q6 (a+b) = q6 a + q6 b := by
      funext p; simp [q6]; split <;> simp
    rw [he]; apply Prod.ext <;> funext p <;> dsimp [OMA.S_mo_422750.gradient] <;> abel
  map_smul' c a := by
    have he : q6 (c • a) = c • q6 a := by
      funext p; simp [q6]
    rw [he]; apply Prod.ext <;> funext p <;> dsimp [OMA.S_mo_422750.gradient] <;> ring

def q8 : Config N →ₗ[ZMod 2] q4 N where
  toFun x := q5 (flux x)
  map_add' x y := by funext p; dsimp [q5,flux]; abel
  map_smul' c x := by funext p; dsimp [q5,flux]; ring

theorem q9 : Function.Injective (q7 (N:=N)) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro a ha
  have hh := (q2 (q6 a)).mp (LinearMap.mem_ker.mp ha)
  funext p
  simpa [q6, p.property] using hh p.val

theorem qa (a : q4 N) : q8 (q7 a) = 0 := by
  change q5 (flux (gradient _)) = 0
  rw [q3]; rfl

theorem qb (x : Config N) : ∑ p, flux x p = 0 := by
  have h₁ : ∑ p : Site N, x.1 (p.1,p.2+1) = ∑ p, x.1 p := by
    have ht (p : Site N) : p + (0,1) = (p.1,p.2+1) := by ext <;> simp
    simpa [ht] using (Equiv.sum_comp (Equiv.addRight ((0,1) : Site N)) x.1)
  have h₂ : ∑ p : Site N, x.2 (p.1+1,p.2) = ∑ p, x.2 p := by
    have ht (p : Site N) : p + (1,0) = (p.1+1,p.2) := by ext <;> simp
    simpa [ht] using (Equiv.sum_comp (Equiv.addRight ((1,0) : Site N)) x.2)
  simp only [flux,Finset.sum_add_distrib,h₁,h₂,q0,zero_add]

def delta (p : Site N) : q4 N := q5 (Pi.single p 1)

theorem horiz (p : Site N) :
    q8 ((Pi.single (p+(0,1)) 1, 0) : Config N) = delta (p+(0,1)) + delta p := by
  classical
  funext q
  dsimp [q8,delta,q5,flux]
  simp [Pi.single_apply, Prod.ext_iff]

theorem vert (p : Site N) :
    q8 ((0, Pi.single (p+(1,0)) 1) : Config N) = delta (p+(1,0)) + delta p := by
  classical
  funext q
  dsimp [q8,delta,q5,flux]
  simp [Pi.single_apply, Prod.ext_iff]

theorem qc : Function.Surjective (q8 (N:=N)) := by
  classical
  let R := LinearMap.range (q8 (N:=N))
  let d (p : Site N) := R.mkQ (delta p)
  have heq (p q : Site N) (hh : delta p + delta q ∈ R) : d p = d q := by
    have h := (Submodule.Quotient.mk_eq_zero R).mpr hh
    change R.mkQ (delta p + delta q) = 0 at h
    rw [map_add] at h
    change d p + d q = 0 at h
    have hq : d q + d q = 0 := by
      change R.mkQ (delta q) + R.mkQ (delta q) = 0
      rw [← map_add]
      have hd : delta q + delta q = 0 := by funext i; exact q0 _
      rw [hd, map_zero]
    simpa [add_assoc, hq] using congrArg (· + d q) h
  have hh (p : Site N) : d (p+(0,1)) = d p := heq _ _ ⟨_, horiz p⟩
  have hv (p : Site N) : d (p+(1,0)) = d p := heq _ _ ⟨_, vert p⟩
  have hd (p : Site N) : d p = d (0,0) := by
    exact (q1 (f:=fun a => d (a,p.2)) (fun a => by simpa using hv (a,p.2)) p.1).trans
      (q1 (f:=fun b => d (0,b)) (fun b => by simpa using hh (0,b)) p.2)
  have dz : delta (0 : Site N) = 0 := by
    funext q; simp [delta,q5,Pi.single_apply,q.property]
  have hs (i : Tail N) : Pi.single i (1 : ZMod 2) ∈ R := by
    have hd' := hd i.val
    change R.mkQ (delta i.val) = R.mkQ (delta 0) at hd'
    rw [dz,map_zero] at hd'
    have hmem := (Submodule.Quotient.mk_eq_zero R).mp hd'
    have hdelta : delta i.val = Pi.single i 1 := by
      funext q; simp [delta,q5,Pi.single_apply, Subtype.ext_iff]
    rwa [hdelta] at hmem
  intro a
  change a ∈ R
  have hh' : (∑ i : Tail N, (a i) • Pi.single i (1 : ZMod 2)) ∈ R :=
    R.sum_mem fun i _ => R.smul_mem _ (hs i)
  convert hh' using 1
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

noncomputable def gauge : Config N →ₗ[ZMod 2] q4 N := q7.leftInverse

theorem qd (a : q4 N) : gauge (q7 a) = a :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr q9) a

noncomputable abbrev qe (N : ℕ) [NeZero N] := (gauge.prod (q8 (N:=N))).ker

noncomputable def qf (f : q4 N) : Config N :=
  let x := (qc f).choose
  x - q7 (gauge x)

theorem qg (f : q4 N) :
    gauge (qf f) = 0 ∧ q8 (qf f) = f := by
  constructor
  · simp [qf,qd]
  · simp [qf,qa,(qc f).choose_spec]

noncomputable def qh : (q4 N × q4 N × qe N) ≃ Config N where
  toFun z := q7 z.1 + qf z.2.1 + z.2.2.val
  invFun x := (gauge x,q8 x,⟨x - (q7 (gauge x) + qf (q8 x)),by
    change (gauge _, q8 _) = 0
    ext1 <;> simp [qd,qa,(qg _).1,(qg _).2]⟩)
  left_inv := by
    rintro ⟨a,f,k⟩
    have hg : gauge k.val = 0 := congrArg Prod.fst k.property
    have hf : q8 k.val = 0 := congrArg Prod.snd k.property
    simp [qd,qa,(qg _).1,(qg _).2,hg,hf]
  right_inv := by intro x; dsimp; abel

theorem qi (z : q4 N × q4 N × qe N) (a : q4 N) :
    qh z + q7 a = qh (z.1+a,z.2) := by
  change _ = q7 (_ + _) + _ + _
  rw [map_add]
  change q7 _ + qf _ + _ + q7 _ = _
  abel

theorem qj (z : q4 N × q4 N × qe N) :
    q8 (qh z) = z.2.1 := by
  have hf : q8 z.2.2.val = 0 := congrArg Prod.snd z.2.2.property
  rw [show qh z = q7 z.1 + qf z.2.1 + z.2.2.val from rfl, map_add,map_add,qa,(qg _).2,hf,zero_add,add_zero]

theorem qk (a : EvenBits N) : (∑ i : Tail N, a.val i.val) = a.val 0 := by
  have hh := a.property
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (0 : Site N)] at hh
  simpa [← add_assoc,q0] using congrArg (a.val 0 + ·) hh

noncomputable def ql : EvenBits N ≃ q4 N where
  toFun a := q5 a.val
  invFun u := ⟨fun p => if h : p ≠ 0 then u ⟨p,h⟩ else ∑ i, u i, by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ (0 : Site N)]
    simp [fun i : Tail N => i.property, q0]⟩
  left_inv a := by
    apply Subtype.ext; funext p
    by_cases h : p = 0
    · subst p; simpa [q5] using qk a
    · simp [h,q5]
  right_inv u := by funext i; simp [q5,i.property]

theorem qm (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b; decide

theorem qn (a b : ZMod 2) : signBit (a+b) = signBit a * signBit b := by
  rcases qm a with rfl|rfl <;> rcases qm b with rfl|rfl <;> norm_num [signBit,q0] <;> decide

theorem qo : Function.Injective signBit := by
  intro a b; rcases qm a with rfl|rfl <;> rcases qm b with rfl|rfl <;> norm_num [signBit]

noncomputable def walsh (a : q4 N) : AddChar (q4 N) ℂ where
  toFun u := signBit (∑ i, a i * u i)
  map_zero_eq_one' := by simp [signBit]
  map_add_eq_mul' u v := by simp [mul_add,Finset.sum_add_distrib,qn]

noncomputable def qp : q4 N ≃ AddChar (q4 N) ℂ := by
  classical
  refine Equiv.ofBijective walsh ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp⟩)
  intro a b h
  funext i
  have hh := DFunLike.congr_fun h (Pi.single i (1 : ZMod 2) : q4 N)
  apply qo
  simpa [walsh,Pi.single_apply, mul_ite] using hh

def qq (v : Site N) : q4 N := fun i =>
  (if i.val = v then 1 else 0) + (if v = 0 then 1 else 0)

theorem qr (v : Site N) : q7 (qq v) = gradient (Pi.single v 1) := by
  classical
  have hh (p : Site N) : q6 (qq v) p =
      (Pi.single v 1 : Bits N) p + (if v = 0 then 1 else 0) := by
    by_cases hp : p = 0
    · subst p; by_cases hv : v = 0 <;> simp [hv,q6,Pi.single_apply,eq_comm,q0]
    · simp [hp,q6,qq,Pi.single_apply,eq_comm]
  apply Prod.ext <;> funext p <;> change q6 (qq v) _ + q6 (qq v) _ = _
  all_goals rw [hh,hh]; generalize (if v = 0 then (1:ZMod 2) else 0) = c
  all_goals dsimp [OMA.S_mo_422750.gradient]; rw [add_add_add_comm,q0,add_zero]

theorem qs (a : EvenBits N) (v : Site N) :
    walsh (ql a) (qq v) = signBit (a.val v) := by
  classical
  change signBit (∑ i : Tail N, a.val i.val * qq v i) = _
  congr 1
  by_cases hv : v = 0
  · subst v; simpa [qq, fun i : Tail N => i.property] using qk a
  · let k : Tail N := ⟨v,hv⟩
    have hh (i : Tail N) : (i.val = v) ↔ i = k := @Subtype.ext_iff _ _ i k |>.symm
    simp [qq,hv,hh, mul_ite,k]

theorem qt : Nat.card (qe N) = 4 := by
  classical
  let k := Fintype.card (Tail N)
  have hc : Fintype.card (Site N) = k+1 := by
    simpa [k] using (Fintype.card_congr (Equiv.optionSubtypeNe (0 : Site N))).symm
  have hh := Fintype.card_congr (qh (N:=N))
  simp only [Fintype.card_prod,Fintype.card_fun,ZMod.card, hc,pow_succ] at hh
  change (2^k) * ((2^k) * Fintype.card (qe N)) = _ at hh
  have ht : (2^k * 2^k) * Fintype.card (qe N) = (2^k * 2^k) * 4 := by
    calc
      _ = 2^k * (2^k * Fintype.card (qe N)) := by ring
      _ = _ := hh
      _ = _ := by ring
  rw [Nat.card_eq_fintype_card]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) ht

noncomputable def qu : qe N ≃ Fin 4 := by
  classical
  exact Fintype.equivOfCardEq (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact qt)

noncomputable def wave (j : q4 N × q4 N × qe N) (x : Config N) : ℂ :=
  if (qh.symm x).2 = j.2 then walsh j.1 (qh.symm x).1 else 0

theorem qv (j z : q4 N × q4 N × qe N) :
    wave j (qh z) = if z.2 = j.2 then walsh j.1 z.1 else 0 := by
  simp [wave]

noncomputable def qw : Module.Basis (q4 N × q4 N × qe N) ℂ (Config N → ℂ) := by
  classical
  apply basisOfLinearIndependentOfCardEqFinrank (b:=wave)
  · apply Fintype.linearIndependent_iff.mpr
    intro g hg j
    have ind : LinearIndependent ℂ (fun a : q4 N => (walsh a : q4 N → ℂ)) :=
      (AddChar.linearIndependent _ _).comp qp qp.injective
    apply Fintype.linearIndependent_iff.mp ind (fun a => g (a,j.2)) _ j.1
    funext u
    have h := congrFun hg (qh (u,j.2))
    rw [Fintype.sum_prod_type] at h
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,qv,mul_ite,mul_zero,Pi.zero_apply] at h ⊢
    convert h using 1
    apply Finset.sum_congr rfl
    intro b _
    symm
    rw [Finset.sum_eq_single j.2]
    · simp
    · intro t _ ht; simp [Ne.symm ht]
    · simp
  · rw [Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_congr qh

theorem qx (j : q4 N × q4 N × qe N) : qw j = wave j := by
  classical
  simp [qw,coe_basisOfLinearIndependentOfCardEqFinrank]

theorem qy (a : Bits N) : ∑ v, signBit (a v) = (N : ℂ)^2 - 2 * weight a := by
  classical
  have hs (b : ZMod 2) : signBit b = 1 - 2 * (if b = 1 then 1 else 0) := by
    rcases qm b with rfl|rfl <;> norm_num [signBit]
  simp only [hs,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp [weight,Site,Fintype.card_prod,
    ZMod.card,pow_two]

end ToricSpectrum

theorem OMA.solution : type_of% @OMA.S_mo_422750.main := by
  classical
  intro N _ _
  let e : (EvenBits N × EvenBits N × Fin 4) ≃
      ToricSpectrum.q4 N × ToricSpectrum.q4 N × ToricSpectrum.qe N :=
    ToricSpectrum.ql.prodCongr (ToricSpectrum.ql.prodCongr ToricSpectrum.qu.symm)
  refine ⟨ToricSpectrum.qw.reindex e.symm, ?_⟩
  intro a f k x
  let j := e (a,f,k)
  change hamiltonian ((ToricSpectrum.qw.reindex e.symm) (a,f,k)) x = _
  rw [Module.Basis.reindex_apply, Equiv.symm_symm,ToricSpectrum.qx]
  change hamiltonian (ToricSpectrum.wave j) x = _ * ToricSpectrum.wave j x
  obtain ⟨z,rfl⟩ := ToricSpectrum.qh.surjective x
  have ha (v : Site N) : ToricSpectrum.wave j (ToricSpectrum.qh z + gradient (Pi.single v 1)) =
      signBit (a.val v) * ToricSpectrum.wave j (ToricSpectrum.qh z) := by
    rw [← ToricSpectrum.qr,ToricSpectrum.qi,ToricSpectrum.qv,ToricSpectrum.qv]
    change (if z.2 = j.2 then ToricSpectrum.walsh (ToricSpectrum.ql a) (z.1+_) else 0) = _
    rw [AddChar.map_add_eq_mul,ToricSpectrum.qs]
    have hj : j.1 = ToricSpectrum.ql a := rfl
    split <;> simp [mul_comm,hj]
  have hf (v : Site N) : signBit (flux (ToricSpectrum.qh z) v) *
      ToricSpectrum.wave j (ToricSpectrum.qh z) =
      signBit (f.val v) * ToricSpectrum.wave j (ToricSpectrum.qh z) := by
    rw [ToricSpectrum.qv]
    by_cases hz : z.2 = j.2
    · have hbits : (⟨flux (ToricSpectrum.qh z), ToricSpectrum.qb _⟩ : EvenBits N) = f := by
        apply ToricSpectrum.ql.injective
        change ToricSpectrum.q8 (ToricSpectrum.qh z) = j.2.1
        rw [ToricSpectrum.qj,hz]
      have hv : flux (ToricSpectrum.qh z) v = f.val v := congrFun (congrArg Subtype.val hbits) v
      rw [hv]
    · simp [hz]
  simp only [hamiltonian, ha,hf,← Finset.sum_mul,ToricSpectrum.qy]
  ring
