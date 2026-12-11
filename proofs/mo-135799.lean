import OMAStatements.S_mo_135799
import Mathlib

-- Problem: mo-135799
-- Upstream: https://mathoverflow.net/questions/135799
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace P135799

open OMA.S_mo_135799 (CommRingData ModData ModHomData SubmodData RingHomData freeMod restrictMod
  IsFinitelyGeneratedMod HasFreeResOfLength IsPseudoCoherentMod IsExactAt IsInSubalg
  IsFiniteTypeAlg HasFiniteTypeNoetherianPres IsPseudoCoherentMap finSumMod finSumRing IsFlatMod
  HasFlatResOfLength HasFiniteTorDim IsPerfectMap intRing ratRing intToRat RatQ RatPre ratSetoid)

theorem self_add_eq {R : CommRingData} (M : ModData R) (a : M.carrier) (h : M.add a a = a) :
    a = M.zero := by
  have h1 : M.add (M.neg a) (M.add a a) = M.add (M.neg a) a := by rw [h]
  rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h1
  exact h1

theorem add_zero' {R : CommRingData} (M : ModData R) (a : M.carrier) : M.add a M.zero = a := by
  rw [M.add_comm, M.zero_add]

theorem hom_zero {R : CommRingData} {M N : ModData R} (f : ModHomData M N) :
    f.toFun M.zero = N.zero := by
  apply self_add_eq
  rw [← f.map_add, M.zero_add]

theorem smul_zero' {R : CommRingData} (M : ModData R) (r : R.carrier) :
    M.smul r M.zero = M.zero := by
  apply self_add_eq
  rw [← M.smul_add, M.zero_add]

def kerMod {R : CommRingData} {n : Nat} {M : ModData R} (ε : ModHomData (freeMod R n) M) :
    ModData R where
  carrier := { v : (freeMod R n).carrier // ε.toFun v = M.zero }
  zero := ⟨(freeMod R n).zero, hom_zero ε⟩
  add x y := ⟨(freeMod R n).add x.1 y.1, by rw [ε.map_add, x.2, y.2, M.zero_add]⟩
  neg x := ⟨(freeMod R n).neg x.1, by
    have h := ε.map_add ((freeMod R n).neg x.1) x.1
    rw [(freeMod R n).add_left_neg, hom_zero ε, x.2, add_zero'] at h
    exact h.symm⟩
  smul r x := ⟨(freeMod R n).smul r x.1, by rw [ε.map_smul, x.2, smul_zero']⟩
  add_assoc x y z := Subtype.ext ((freeMod R n).add_assoc x.1 y.1 z.1)
  add_comm x y := Subtype.ext ((freeMod R n).add_comm x.1 y.1)
  zero_add x := Subtype.ext ((freeMod R n).zero_add x.1)
  add_left_neg x := Subtype.ext ((freeMod R n).add_left_neg x.1)
  one_smul x := Subtype.ext ((freeMod R n).one_smul x.1)
  mul_smul r s x := Subtype.ext ((freeMod R n).mul_smul r s x.1)
  smul_add r x y := Subtype.ext ((freeMod R n).smul_add r x.1 y.1)
  add_smul r s x := Subtype.ext ((freeMod R n).add_smul r s x.1)

theorem noeth_pc (P : CommRingData) (hN : OMA.S_mo_135799.IsNoetherianRing P) :
    ∀ (m : Nat) (M : ModData P), IsFinitelyGeneratedMod M → HasFreeResOfLength m M := by
  intro m
  induction m with
  | zero =>
    intro M hfg
    obtain ⟨n, ε, hs⟩ := hfg
    exact HasFreeResOfLength.zero n ε hs
  | succ m ih =>
    intro M hfg
    obtain ⟨n, ε, hs⟩ := hfg
    let Ks : SubmodData (freeMod P n) :=
      { mem := fun v => ε.toFun v = M.zero
        zero_mem := hom_zero ε
        add_mem := fun hx hy => by rw [ε.map_add, hx, hy, M.zero_add]
        smul_mem := fun r _ hx => by rw [ε.map_smul, hx, smul_zero'] }
    obtain ⟨m', π, hπ⟩ := hN n Ks
    let ι : ModHomData (kerMod ε) (freeMod P n) := ⟨Subtype.val, fun _ _ => rfl, fun _ _ => rfl⟩
    have hex : IsExactAt π ε :=
      ⟨fun a => (hπ (π.toFun a)).mpr ⟨a, rfl⟩, fun b hb => (hπ b).mp hb⟩
    have hK : ∀ v, ε.toFun v = M.zero ↔ ∃ k, ι.toFun k = v :=
      fun v => ⟨fun h => ⟨⟨v, h⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.2⟩
    have hinj : ∀ k₁ k₂, ι.toFun k₁ = ι.toFun k₂ → k₁ = k₂ := fun _ _ h => Subtype.ext h
    have hKfg : IsFinitelyGeneratedMod (kerMod ε) := by
      refine ⟨m', ⟨fun u => ⟨π.toFun u, (hπ _).mpr ⟨u, rfl⟩⟩,
        fun x y => Subtype.ext (π.map_add x y), fun r x => Subtype.ext (π.map_smul r x)⟩, ?_⟩
      intro k
      obtain ⟨u, hu⟩ := (hπ k.1).mp k.2
      exact ⟨u, Subtype.ext hu⟩
    exact HasFreeResOfLength.succ n ε hs m' π hex (kerMod ε) ι hK hinj (ih _ hKfg)

theorem pc_map {A B : CommRingData} (φ : RingHomData A B) (h : HasFiniteTypeNoetherianPres φ) :
    IsPseudoCoherentMap φ := by
  obtain ⟨P, ι, π, hc, hN, hft, hs⟩ := h
  refine ⟨P, ι, π, hc, hft, hs, fun m => noeth_pc P hN m _ ?_⟩
  refine ⟨1, ⟨fun v => π.toFun (v 0), fun x y => π.map_add _ _, fun r x => π.map_mul _ _⟩, ?_⟩
  intro b
  obtain ⟨p, hp⟩ := hs b
  exact ⟨fun _ => p, hp⟩

end P135799

namespace P135799

open OMA.S_mo_135799 (CommRingData ModData ModHomData SubmodData RingHomData freeMod restrictMod
  IsInSubalg IsFiniteTypeAlg finSumMod finSumRing IsFlatMod
  intRing ratRing intToRat RatQ RatPre ratSetoid)

theorem noeth_transfer (R : CommRingData) (S : Type) [CommRing S] [IsNoetherianRing S]
    (e : R.carrier ≃ S) (hadd : ∀ a b, e (R.add a b) = e a + e b)
    (hmul : ∀ a b, e (R.mul a b) = e a * e b) : OMA.S_mo_135799.IsNoetherianRing R := by
  have hz : e R.zero = 0 := by
    have h := hadd R.zero R.zero
    rw [R.zero_add] at h
    have : e R.zero + e R.zero - e R.zero = e R.zero - e R.zero := by rw [← h]
    simpa using this
  have hsadd : ∀ x y : S, e.symm (x + y) = R.add (e.symm x) (e.symm y) := by
    intro x y; apply e.injective; rw [hadd]; simp
  have hsmul : ∀ x y : S, e.symm (x * y) = R.mul (e.symm x) (e.symm y) := by
    intro x y; apply e.injective; rw [hmul]; simp
  have hs0 : e.symm 0 = R.zero := by rw [← hz]; simp
  intro n P
  let N : Submodule S (Fin n → S) :=
    { carrier := {w | P.mem (fun i => e.symm (w i))}
      add_mem' := fun {a b} ha hb => by
        have := P.add_mem ha hb
        simp only [Set.mem_setOf_eq, Pi.add_apply, hsadd]
        exact this
      zero_mem' := by
        simp only [Set.mem_setOf_eq, Pi.zero_apply, hs0]
        exact P.zero_mem
      smul_mem' := fun c {a} ha => by
        have := P.smul_mem (e.symm c) ha
        simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, hsmul]
        exact this }
  have hfg : N.FG := IsNoetherian.noetherian N
  obtain ⟨m, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  refine ⟨m, ⟨fun u i => e.symm (∑ j, e (u j) * s j i), ?_, ?_⟩, ?_⟩
  · intro x y
    funext i
    show e.symm _ = R.add (e.symm _) (e.symm _)
    rw [← hsadd]
    congr 1
    show ∑ j, e (R.add (x j) (y j)) * s j i = _
    simp only [hadd, add_mul, Finset.sum_add_distrib]
  · intro r x
    funext i
    show e.symm _ = R.mul r (e.symm _)
    apply e.injective
    rw [hmul]
    simp only [Equiv.apply_symm_apply]
    show ∑ j, e (R.mul r (x j)) * s j i = _
    simp only [hmul, Finset.mul_sum, mul_assoc]
  · intro v
    have hv : P.mem v ↔ (fun i => e (v i)) ∈ N := by
      show P.mem v ↔ P.mem (fun i => e.symm (e (v i)))
      simp
    rw [hv, ← hs, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨fun j => e.symm (c j), ?_⟩
      funext i
      apply e.injective
      have := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      simp [this]
    · rintro ⟨u, hu⟩
      refine ⟨fun j => e (u j), ?_⟩
      funext i
      have := congrFun hu i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← this]
      simp

def toQ : RatQ → ℚ :=
  Quotient.lift (s := ratSetoid) (fun x : RatPre => (x.num : ℚ) / (x.den : ℚ)) (by
    intro a b h
    have h' : a.num * (b.den : ℤ) = b.num * (a.den : ℤ) := h
    have ha : (a.den : ℚ) ≠ 0 := by have := a.den_pos; positivity
    have hb : (b.den : ℚ) ≠ 0 := by have := b.den_pos; positivity
    rw [div_eq_div_iff ha hb]
    exact_mod_cast h')

def ofQ (q : ℚ) : RatQ := Quotient.mk ratSetoid ⟨q.num, q.den, q.den_pos⟩

theorem toQ_ofQ (q : ℚ) : toQ (ofQ q) = q := by
  show (q.num : ℚ) / (q.den : ℚ) = q
  exact Rat.num_div_den q

theorem toQ_inj : Function.Injective toQ := by
  intro x y h
  induction x using Quotient.inductionOn with
  | h a =>
  induction y using Quotient.inductionOn with
  | h b =>
  apply Quotient.sound
  have h1 : (a.num : ℚ) / (a.den : ℚ) = (b.num : ℚ) / (b.den : ℚ) := h
  have ha : (a.den : ℚ) ≠ 0 := by have := a.den_pos; positivity
  have hb : (b.den : ℚ) ≠ 0 := by have := b.den_pos; positivity
  rw [div_eq_div_iff ha hb] at h1
  show a.num * (b.den : ℤ) = b.num * (a.den : ℤ)
  exact_mod_cast h1

theorem toQ_add (x y : RatQ) : toQ (ratRing.add x y) = toQ x + toQ y := by
  induction x using Quotient.inductionOn with
  | h a =>
  induction y using Quotient.inductionOn with
  | h b =>
  show ((a.num * (b.den : ℤ) + b.num * (a.den : ℤ) : ℤ) : ℚ) / ((a.den * b.den : ℕ) : ℚ) =
    (a.num : ℚ) / (a.den : ℚ) + (b.num : ℚ) / (b.den : ℚ)
  have ha : (a.den : ℚ) ≠ 0 := by have := a.den_pos; positivity
  have hb : (b.den : ℚ) ≠ 0 := by have := b.den_pos; positivity
  rw [div_add_div _ _ ha hb]
  push_cast
  ring

theorem toQ_mul (x y : RatQ) : toQ (ratRing.mul x y) = toQ x * toQ y := by
  induction x using Quotient.inductionOn with
  | h a =>
  induction y using Quotient.inductionOn with
  | h b =>
  show ((a.num * b.num : ℤ) : ℚ) / ((a.den * b.den : ℕ) : ℚ) =
    (a.num : ℚ) / (a.den : ℚ) * ((b.num : ℚ) / (b.den : ℚ))
  push_cast
  rw [div_mul_div_comm]

theorem toQ_zero : toQ ratRing.zero = 0 := by
  show ((0 : ℤ) : ℚ) / ((1 : ℕ) : ℚ) = 0
  simp

theorem toQ_int (n : ℤ) : toQ (intToRat.toFun n) = n := by
  show ((n : ℤ) : ℚ) / ((1 : ℕ) : ℚ) = n
  simp

noncomputable def eQ : RatQ ≃ ℚ :=
  Equiv.ofBijective toQ ⟨toQ_inj, fun q => ⟨ofQ q, toQ_ofQ q⟩⟩

theorem rat_noeth : OMA.S_mo_135799.IsNoetherianRing ratRing :=
  noeth_transfer ratRing ℚ eQ toQ_add toQ_mul

theorem int_noeth : OMA.S_mo_135799.IsNoetherianRing intRing :=
  noeth_transfer intRing ℤ (Equiv.refl Int) (fun _ _ => rfl) (fun _ _ => rfl)

theorem toQ_finSum : ∀ (n : Nat) (f : Fin n → (restrictMod intToRat).carrier),
    toQ (finSumMod (restrictMod intToRat) f) = ∑ i, toQ (f i) := by
  intro n
  induction n with
  | zero => intro f; simp only [Finset.univ_eq_empty, Finset.sum_empty]; exact toQ_zero
  | succ n ih =>
    intro f
    rw [Fin.sum_univ_succ, ← ih]
    exact toQ_add _ _

theorem finSumRing_int : ∀ (n : Nat) (f : Fin n → Int), finSumRing intRing f = ∑ i, f i := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
    intro f
    rw [Fin.sum_univ_succ, ← ih]
    rfl

theorem toQ_smul (r : Int) (x : RatQ) :
    toQ ((restrictMod intToRat).smul r x) = r * toQ x := by
  show toQ (ratRing.mul (intToRat.toFun r) x) = _
  erw [toQ_mul, toQ_int]

theorem flat_rat : IsFlatMod (restrictMod intToRat) := by
  intro n r m hsum
  let r' : Fin n → ℤ := fun i => r i
  let q : Fin n → ℚ := fun i => toQ (m i)
  let D : ℕ := ∏ i, (q i).den
  have hD : (D : ℚ) ≠ 0 := by
    have : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (q i).den_nz)
    exact_mod_cast this
  have hdvd : ∀ i, (q i).den ∣ D := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let a : Fin n → Int := fun i => (q i).num * ((D / (q i).den : ℕ) : ℤ)
  have ha : ∀ i, (a i : ℚ) = q i * D := by
    intro i
    have hd : ((q i).den : ℚ) ≠ 0 := by exact_mod_cast (q i).den_nz
    simp only [a]
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (hdvd i) hd]
    conv_rhs => rw [← Rat.num_div_den (q i)]
    field_simp
  refine ⟨1, fun i _ => a i, fun _ => ofQ (1 / D), ?_, ?_⟩
  · intro i
    apply toQ_inj
    erw [toQ_finSum, Fin.sum_univ_one, toQ_smul, toQ_ofQ, ha]
    field_simp
    rfl
  · intro _
    erw [finSumRing_int]
    have h1 := congrArg toQ hsum
    erw [toQ_finSum, toQ_zero] at h1
    have h1' : ∑ i, ((r' i : Int) : ℚ) * q i = 0 := by
      rw [← h1]; apply Finset.sum_congr rfl; intro i _; exact (toQ_smul (r i) (m i)).symm
    clear h1
    have h1 := h1'
    have h2 : ((∑ i, r' i * a i : ℤ) : ℚ) = 0 := by
      push_cast
      simp only [ha]
      have : ∑ i, ((r' i : Int) : ℚ) * (q i * D) = (∑ i, ((r' i : Int) : ℚ) * q i) * D := by
        rw [Finset.sum_mul]; congr 1; funext i; ring
      rw [this, h1, zero_mul]
    exact_mod_cast h2

theorem not_ft : ¬ IsFiniteTypeAlg intToRat := by
  rintro ⟨r, g, hg⟩
  let D : ℕ := ∏ i, (toQ (g i)).den
  have hDpos : 0 < D := Finset.prod_pos (fun i _ => (toQ (g i)).den_pos)
  have hinv : ∀ x, IsInSubalg intToRat g x → ∃ (k : ℕ) (z : ℤ), toQ x * (D : ℚ) ^ k = z := by
    intro x hx
    induction hx with
    | ofBase a => exact ⟨0, a, by erw [toQ_int]; simp⟩
    | ofGen i =>
      have hdvd : (toQ (g i)).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      refine ⟨1, (toQ (g i)).num * ((D / (toQ (g i)).den : ℕ) : ℤ), ?_⟩
      have hd : ((toQ (g i)).den : ℚ) ≠ 0 := by exact_mod_cast (toQ (g i)).den_nz
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hd, pow_one]
      conv_lhs => rw [← Rat.num_div_den (toQ (g i))]
      field_simp
    | add _ _ ih1 ih2 =>
      obtain ⟨k1, z1, h1⟩ := ih1
      obtain ⟨k2, z2, h2⟩ := ih2
      refine ⟨k1 + k2, z1 * (D : ℤ) ^ k2 + z2 * (D : ℤ) ^ k1, ?_⟩
      erw [toQ_add]
      push_cast
      rw [← h1, ← h2]
      ring
    | mul _ _ ih1 ih2 =>
      obtain ⟨k1, z1, h1⟩ := ih1
      obtain ⟨k2, z2, h2⟩ := ih2
      refine ⟨k1 + k2, z1 * z2, ?_⟩
      erw [toQ_mul]
      push_cast
      rw [← h1, ← h2]
      ring
  obtain ⟨p, hpD, hp⟩ := Nat.exists_infinite_primes (D + 1)
  obtain ⟨k, z, hz⟩ := hinv (ofQ (1 / (p : ℚ))) (hg _)
  rw [toQ_ofQ] at hz
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h2 : ((D : ℤ) ^ k : ℤ) = (p : ℤ) * z := by
    have : (D : ℚ) ^ k = p * z := by rw [← hz]; field_simp
    exact_mod_cast this
  have h3 : (p : ℤ) ∣ (D : ℤ) ^ k := ⟨z, h2⟩
  have h4 : p ∣ D ^ k := by exact_mod_cast h3
  have h5 : p ∣ D := hp.dvd_of_dvd_pow h4
  have := Nat.le_of_dvd hDpos h5
  omega

theorem not_pc : ¬ OMA.S_mo_135799.IsPseudoCoherentMap intToRat := by
  rintro ⟨P, ι, π, hc, ⟨r, g, hg⟩, hs, _⟩
  apply not_ft
  refine ⟨r, fun i => π.toFun (g i), fun b => ?_⟩
  obtain ⟨p, rfl⟩ := hs b
  have := hg p
  induction this with
  | ofBase a => rw [hc]; exact IsInSubalg.ofBase a
  | ofGen i => exact IsInSubalg.ofGen i
  | add _ _ ih1 ih2 => rw [π.map_add]; exact IsInSubalg.add ih1 ih2
  | mul _ _ ih1 ih2 => rw [π.map_mul]; exact IsInSubalg.mul ih1 ih2

end P135799

theorem OMA.solution : type_of% @OMA.S_mo_135799.main := by
  refine ⟨⟨fun P M hN hfg m => P135799.noeth_pc P hN m M hfg, fun A B φ h => P135799.pc_map φ h⟩,
    ⟨fun A B φ h => h.2, fun A B φ h => ⟨fun ht => ⟨P135799.pc_map φ h, ht⟩, fun hp => hp.2⟩⟩,
    P135799.int_noeth, P135799.rat_noeth, P135799.flat_rat,
    ⟨0, OMA.S_mo_135799.HasFlatResOfLength.zero P135799.flat_rat⟩, P135799.not_ft,
    P135799.not_pc, fun h => P135799.not_pc h.1⟩
