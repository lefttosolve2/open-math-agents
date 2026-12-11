import OMAStatements.S_mo_120434
import Mathlib.Tactic.Abel

/- Crux:
  ∀ (M : FrobMod) (U : IntegralSub M) (E n : ℕ) (y : M.carrier),
    (∀ w : M.carrier, U.mem w → M.frob w = w → E • w = 0) →
    U.mem y →
    (M.frob^[n]) (frobSubId M y) = frobSubId M y →
    (M.frob^[n * E]) y = y.
-/

namespace OMA.S_mo_120434

private def langHom (M : FrobMod) : M.carrier →+ M.carrier where
  toFun := frobSubId M
  map_zero' := by simp [frobSubId]
  map_add' x y := by simp only [frobSubId, map_add, add_sub_add_comm]

private theorem period_mul (M : FrobMod) {n : ℕ} {x : M.carrier}
    (hx : (M.frob^[n]) x = x) (k : ℕ) : (M.frob^[n * k]) x = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, hx, ih]

private theorem integral_iterate {M : FrobMod} (U : IntegralSub M)
    {y : M.carrier} (hy : U.mem y) (n : ℕ) : U.mem ((M.frob^[n]) y) := by
  induction n with
  | zero => exact hy
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact U.frob_mem ih

private theorem iterate_map (f : FrobHom M N) (n : ℕ) (x : M.carrier) :
    f.toAddHom ((M.frob^[n]) x) = (N.frob^[n]) (f.toAddHom x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', f.comm_frob, ih]

private theorem map_lang (f : FrobHom M N) (x : M.carrier) :
    f.toAddHom (frobSubId M x) = frobSubId N (f.toAddHom x) := by
  rw [frobSubId, map_sub, f.comm_frob, frobSubId]

private theorem lang_sub (M : FrobMod) (x y : M.carrier) :
    frobSubId M (x - y) = frobSubId M x - frobSubId M y :=
  (langHom M).map_sub x y

private def langFrobHom (M : FrobMod) : FrobHom M M where
  toAddHom := langHom M
  comm_frob x := (M.frob.map_sub (M.frob x) x).symm

private theorem periodic_integral_lift (M : FrobMod) (U : IntegralSub M)
    (E n : ℕ) (y : M.carrier)
    (hE : ∀ w : M.carrier, U.mem w → M.frob w = w → E • w = 0)
    (hy : U.mem y)
    (hperiod : (M.frob^[n]) (frobSubId M y) = frobSubId M y) :
    (M.frob^[n * E]) y = y := by
  let w := (M.frob^[n]) y - y
  have hintegral : U.mem w := by
    unfold w
    rw [sub_eq_add_neg]
    exact U.add_mem (integral_iterate U hy n) (U.neg_mem hy)
  have hfixed : M.frob w = w := by
    have hcomm := iterate_map (langFrobHom M) n y
    change frobSubId M ((M.frob^[n]) y) = (M.frob^[n]) (frobSubId M y) at hcomm
    rw [hperiod] at hcomm
    apply sub_eq_zero.mp
    change langHom M ((M.frob^[n]) y - y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hcomm
  have hstep : ∀ k : ℕ, (M.frob^[n * k]) y = y + k • w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih]
      have htranslate : ∀ j : ℕ,
          (M.frob^[j]) (y + k • w) = (M.frob^[j]) y + k • w := by
        intro j
        induction j with
        | zero => rfl
        | succ j hj =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hj,
            map_add, map_nsmul, hfixed]
      rw [htranslate, succ_nsmul]
      unfold w
      abel
  rw [hstep, hE w hintegral hfixed, add_zero]

private def coin (M : FrobMod) : M.carrier →+ Coinvar M where
  toFun := Quotient.mk (coinvarSetoid M)
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem coin_eq_iff (M : FrobMod) (x y : M.carrier) :
    coin M x = coin M y ↔ ∃ z : M.carrier, x - y = frobSubId M z :=
  Quotient.eq

private theorem coin_eq_zero_iff (M : FrobMod) (x : M.carrier) :
    coin M x = 0 ↔ ∃ z : M.carrier, x = frobSubId M z := by
  rw [← (coin M).map_zero, coin_eq_iff, sub_zero]

private theorem common_period {I : Type*} (M : I → FrobMod)
    (y : ∀ v, (M v).carrier) (S : List I) :
    ∃ k : ℕ, 0 < k ∧ ∀ v ∈ S, ((M v).frob^[k]) (y v) = y v := by
  induction S with
  | nil => exact ⟨1, Nat.one_pos, by simp⟩
  | cons a S ih =>
    obtain ⟨k, hk, hS⟩ := ih
    obtain ⟨n, hn, ha⟩ := (M a).discrete (y a)
    refine ⟨n * k, Nat.mul_pos hn hk, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with heq | hv
    · subst v
      exact period_mul (M a) ha k
    · rw [Nat.mul_comm]
      exact period_mul (M v) (hS v hv) n

private theorem iterate_at_zero (M : FrobMod) (n : ℕ) :
    (M.frob^[n]) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

private def evalFrob {I : Type*} (M : I → FrobMod)
    (U : ∀ v, IntegralSub (M v)) (v : I) : FrobHom (RestrictedProd M U) (M v) where
  toAddHom :=
    { toFun := fun x => x.1 v
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  comm_frob _ := rfl

private theorem restricted_lift {I : Type*} (M : I → FrobMod)
    (U : ∀ v, IntegralSub (M v)) (hLang : ∀ v, HasLangSurj (U v))
    {E : ℕ} (hEpos : 0 < E)
    (hE : ∀ v w, (U v).mem w → (M v).frob w = w → E • w = 0)
    (x : (RestrictedProd M U).carrier)
    (hx : ∀ v, ∃ y, frobSubId (M v) y = x.1 v) :
    ∃ y : (RestrictedProd M U).carrier, frobSubId (RestrictedProd M U) y = x := by
  classical
  obtain ⟨S, hS⟩ := x.2.1
  obtain ⟨n, hn, hperiod⟩ := x.2.2
  have hlift : ∀ v, ∃ y, frobSubId (M v) y = x.1 v ∧ (v ∉ S → (U v).mem y) := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨y, hy⟩ := hx v
      exact ⟨y, hy, fun hv' => (hv' hv).elim⟩
    · obtain ⟨y, hy, hxy⟩ := hLang v (x.1 v) (hS v hv)
      exact ⟨y, hxy, fun _ => hy⟩
  choose y hy hyIntegral using hlift
  obtain ⟨k, hk, hkfix⟩ := common_period M y S
  have hyPeriod : ∀ v, ((M v).frob^[(n * E) * k]) (y v) = y v := by
    intro v
    by_cases hv : v ∈ S
    · rw [Nat.mul_comm]
      exact period_mul (M v) (hkfix v hv) (n * E)
    · have hfix := periodic_integral_lift (M v) (U v) E n (y v) (hE v)
        (hyIntegral v hv) (by rw [hy v]; exact hperiod v)
      exact period_mul (M v) hfix k
  let z : (RestrictedProd M U).carrier :=
    ⟨y, ⟨S, hyIntegral⟩, ⟨(n * E) * k, Nat.mul_pos (Nat.mul_pos hn hEpos) hk, hyPeriod⟩⟩
  refine ⟨z, Subtype.ext (funext fun v => ?_)⟩
  change (evalFrob M U v).toAddHom (frobSubId (RestrictedProd M U) z) = x.1 v
  rw [map_lang]
  exact hy v

private theorem restricted_proj_bijective {I : Type*} (M : I → FrobMod)
    (U : ∀ v, IntegralSub (M v)) (hLang : ∀ v, HasLangSurj (U v))
    {E : ℕ} (hEpos : 0 < E)
    (hE : ∀ v w, (U v).mem w → (M v).frob w = w → E • w = 0) :
    Function.Bijective (restrictedCoinvarProj M U hLang) := by
  classical
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y hxy
    have hcoord : ∀ v, ∃ z, frobSubId (M v) z = (x - y).1 v := by
      intro v
      have heq := congrFun (congrArg Subtype.val hxy) v
      change coin (M v) (x.1 v) = coin (M v) (y.1 v) at heq
      obtain ⟨z, hz⟩ := (coin_eq_iff _ _ _).mp heq
      refine ⟨z, ?_⟩
      rw [← hz]
      exact ((evalFrob M U v).toAddHom.map_sub x y).symm
    obtain ⟨z, hz⟩ := restricted_lift M U hLang hEpos hE (x - y) hcoord
    exact Quotient.sound ⟨z, hz.symm⟩
  · intro a
    obtain ⟨S, hS⟩ := a.2
    have hrep : ∀ v, ∃ y, coin (M v) y = a.1 v ∧ (v ∉ S → y = 0) := by
      intro v
      by_cases hv : v ∈ S
      · obtain ⟨y, hy⟩ := Quotient.exists_rep (a.1 v)
        exact ⟨y, hy, fun hv' => (hv' hv).elim⟩
      · exact ⟨0, (hS v hv).symm, fun _ => rfl⟩
    choose y hy hyZero using hrep
    obtain ⟨k, hk, hkfix⟩ := common_period M y S
    have hyIntegral : ∀ v ∉ S, (U v).mem (y v) := by
      intro v hv
      rw [hyZero v hv]
      exact (U v).zero_mem
    have hyPeriod : ∀ v, ((M v).frob^[k]) (y v) = y v := by
      intro v
      by_cases hv : v ∈ S
      · exact hkfix v hv
      · rw [hyZero v hv, iterate_at_zero]
    refine ⟨coin (RestrictedProd M U) ⟨y, ⟨S, hyIntegral⟩, ⟨k, hk, hyPeriod⟩⟩, ?_⟩
    exact Subtype.ext (funext hy)

private theorem norm_map (f : FrobHom M N) (n : ℕ) (x : M.carrier) :
    f.toAddHom (frobNorm M n x) = frobNorm N n (f.toAddHom x) := by
  induction n with
  | zero => exact map_zero _
  | succ n ih => rw [frobNorm, frobNorm, map_add, ih, iterate_map]

private theorem norm_shift (M : FrobMod) (n k : ℕ) (x : M.carrier) :
    frobNorm M (n + k) x = frobNorm M n x + frobNorm M k ((M.frob^[n]) x) := by
  induction k with
  | zero => simp [frobNorm]
  | succ k ih =>
    rw [Nat.add_succ, frobNorm, ih, frobNorm, add_assoc]
    have hiter : (M.frob^[n + k]) x = (M.frob^[k]) ((M.frob^[n]) x) := by
      rw [Nat.add_comm, Function.iterate_add_apply]
    rw [hiter]

private theorem norm_mul_period (M : FrobMod) {n : ℕ} {x : M.carrier}
    (hx : (M.frob^[n]) x = x) (k : ℕ) :
    frobNorm M (n * k) x = k • frobNorm M n x := by
  induction k with
  | zero => simp [frobNorm]
  | succ k ih =>
    rw [Nat.mul_succ, norm_shift, period_mul M hx k, ih, succ_nsmul]

private theorem lang_norm (M : FrobMod) (n : ℕ) (x : M.carrier) :
    frobSubId M (frobNorm M n x) = (M.frob^[n]) x - x := by
  induction n with
  | zero => simp [frobNorm, frobSubId]
  | succ n ih =>
    change langHom M (frobNorm M n x + (M.frob^[n]) x) = _
    rw [map_add]
    change frobSubId M (frobNorm M n x) + frobSubId M ((M.frob^[n]) x) = _
    rw [ih, Function.iterate_succ_apply', frobSubId]
    abel

private theorem norm_lang (M : FrobMod) (n : ℕ) (x : M.carrier) :
    frobNorm M n (frobSubId M x) = (M.frob^[n]) x - x :=
  (norm_map (langFrobHom M) n x).symm.trans (lang_norm M n x)

private theorem norm_nsmul (M : FrobMod) (n k : ℕ) (x : M.carrier) :
    frobNorm M n (k • x) = k • frobNorm M n x := by
  let f : FrobHom M M :=
    { toAddHom :=
        { toFun := fun y => k • y
          map_zero' := nsmul_zero k
          map_add' := fun y z => nsmul_add y z k }
      comm_frob := fun y => (map_nsmul M.frob k y).symm }
  exact (norm_map f n x).symm

private theorem coin_iterate (M : FrobMod) (n : ℕ) (x : M.carrier) :
    coin M ((M.frob^[n]) x) = coin M x :=
  (coin_eq_iff _ _ _).mpr ⟨frobNorm M n x, (lang_norm M n x).symm⟩

private theorem coin_norm (M : FrobMod) (n : ℕ) (x : M.carrier) :
    coin M (frobNorm M n x) = n • coin M x := by
  induction n with
  | zero => simp [frobNorm]
  | succ n ih => rw [frobNorm, map_add, ih, coin_iterate, succ_nsmul]

private def IsCocycle (M : FrobMod) (x : M.carrier) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (M.frob^[n]) x = x ∧ frobNorm M n x = 0

private theorem cocycle_of_torsion (M : FrobMod) (x : M.carrier)
    (h : ∃ k : ℕ, 0 < k ∧ k • coin M x = 0) : IsCocycle M x := by
  obtain ⟨k, hk, hkx⟩ := h
  rw [← map_nsmul] at hkx
  obtain ⟨y, hy⟩ := (coin_eq_zero_iff M _).mp hkx
  obtain ⟨p, hp, hpx⟩ := M.discrete x
  obtain ⟨q, hq, hqy⟩ := M.discrete y
  let n := p * q
  have hnx : (M.frob^[n]) x = x := period_mul M hpx q
  have hny : (M.frob^[n]) y = y := by
    unfold n
    rw [Nat.mul_comm]
    exact period_mul M hqy p
  refine ⟨n * k, Nat.mul_pos (Nat.mul_pos hp hq) hk, period_mul M hnx k, ?_⟩
  rw [norm_mul_period M hnx, ← norm_nsmul, hy, norm_lang, hny, sub_self]

private theorem cocycle_lang (M : FrobMod) (x : M.carrier) : IsCocycle M (frobSubId M x) := by
  obtain ⟨n, hn, hx⟩ := M.discrete x
  refine ⟨n, hn, ?_, ?_⟩
  · change (M.frob^[n]) ((langFrobHom M).toAddHom x) = (langFrobHom M).toAddHom x
    rw [← iterate_map, hx]
  · rw [norm_lang, hx, sub_self]

private theorem cocycle_reflect (f : FrobHom M N) (hf : Function.Injective f.toAddHom)
    (x : M.carrier) (h : IsCocycle N (f.toAddHom x)) : IsCocycle M x := by
  obtain ⟨n, hn, hfix, hnorm⟩ := h
  refine ⟨n, hn, hf ?_, hf ?_⟩
  · rw [iterate_map, hfix]
  · rw [norm_map, hnorm, map_zero]

private theorem h1_to_coin_bijective (M : FrobMod) :
    Function.Bijective (contH1ToCoinvarTors M) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y hxy
    have h := congrArg Subtype.val hxy
    exact Quotient.sound ((coin_eq_iff M x.1 y.1).mp h)
  · rintro ⟨c, hc⟩
    revert hc
    refine Quotient.inductionOn c ?_
    intro x hx
    exact ⟨Quotient.mk (contH1Setoid M) ⟨x, cocycle_of_torsion M x hx⟩, Subtype.ext rfl⟩

private def h1Coin (M : FrobMod) (c : ContH1 M) : Coinvar M :=
  (contH1ToCoinvarTors M c).1

private theorem h1Coin_injective (M : FrobMod) : Function.Injective (h1Coin M) :=
  fun _ _ h => (h1_to_coin_bijective M).1 (Subtype.ext h)

private theorem h1Map_surjective {A B C : FrobMod} (ι : FrobHom A B) (π : FrobHom B C)
    (h : ShortExactFrob ι π) (hA : IsTorsionCoinvar A) :
    Function.Surjective (contH1Map π) := by
  intro c
  refine Quotient.inductionOn c ?_
  intro x
  obtain ⟨n, hn, _, hnorm⟩ := x.2
  obtain ⟨b, hb⟩ := h.surj x.1
  obtain ⟨a, ha⟩ := (h.exact (frobNorm B n b)).mp (by rw [norm_map, hb, hnorm])
  obtain ⟨k, hk, hka⟩ := hA (coin A a)
  rw [← map_nsmul] at hka
  obtain ⟨t, ht⟩ := (coin_eq_zero_iff A _).mp hka
  have hkb : coin B (k • frobNorm B n b) = 0 := by
    apply (coin_eq_zero_iff B _).mpr
    refine ⟨ι.toAddHom t, ?_⟩
    rw [← ha, ← map_nsmul, ht, map_lang]
  rw [map_nsmul, coin_norm, ← mul_smul] at hkb
  refine ⟨Quotient.mk (contH1Setoid B)
    ⟨b, cocycle_of_torsion B b ⟨k * n, Nat.mul_pos hk hn, hkb⟩⟩, ?_⟩
  apply h1Coin_injective C
  change coin C (π.toAddHom b) = coin C x.1
  rw [hb]

private theorem h1_exact_at_middle {A B C : FrobMod} (ι : FrobHom A B) (π : FrobHom B C)
    (h : ShortExactFrob ι π) (b : ContH1 B) :
    contH1Map π b = contH1Zero C ↔ ∃ a : ContH1 A, contH1Map ι a = b := by
  refine Quotient.inductionOn b ?_
  intro x
  constructor
  · intro hx
    have hzero := congrArg (h1Coin C) hx
    change coin C (π.toAddHom x.1) = 0 at hzero
    obtain ⟨c, hc⟩ := (coin_eq_zero_iff C _).mp hzero
    obtain ⟨b, hb⟩ := h.surj c
    obtain ⟨a, ha⟩ := (h.exact (x.1 - frobSubId B b)).mp
      (by rw [map_sub, map_lang, hb, hc, sub_self])
    have hcoin : coin B (ι.toAddHom a) = coin B x.1 := by
      symm
      refine (coin_eq_iff B _ _).mpr ⟨b, ?_⟩
      rw [ha]
      abel
    have haB : IsCocycle B (ι.toAddHom a) := by
      apply cocycle_of_torsion B
      rw [hcoin]
      exact (contH1ToCoinvarTors B (Quotient.mk (contH1Setoid B) x)).2
    refine ⟨Quotient.mk (contH1Setoid A) ⟨a, cocycle_reflect ι h.inj a haB⟩, ?_⟩
    exact h1Coin_injective B hcoin
  · rintro ⟨a, ha⟩
    rw [← ha]
    clear ha
    refine Quotient.inductionOn a ?_
    intro y
    apply h1Coin_injective C
    change coin C (π.toAddHom (ι.toAddHom y.1)) = 0
    rw [(h.exact _).mpr ⟨y.1, rfl⟩, map_zero]

private theorem cohomology_exact (A B C : FrobMod) (ι : FrobHom A B) (π : FrobHom B C)
    (h : ShortExactFrob ι π) :
    ∃ δ : FrobH0 C → ContH1 A,
      Function.Injective (frobH0Map ι) ∧
      (∀ y : FrobH0 B, (frobH0Map π y).1 = 0 ↔ ∃ x : FrobH0 A, frobH0Map ι x = y) ∧
      (∀ z : FrobH0 C, δ z = contH1Zero A ↔ ∃ y : FrobH0 B, frobH0Map π y = z) ∧
      (∀ a : ContH1 A, contH1Map ι a = contH1Zero B ↔ ∃ z : FrobH0 C, δ z = a) ∧
      (∀ b : ContH1 B, contH1Map π b = contH1Zero C ↔ ∃ a : ContH1 A, contH1Map ι a = b) ∧
      (IsTorsionCoinvar A → Function.Surjective (contH1Map π)) := by
  classical
  have hzero (a : A.carrier) : π.toAddHom (ι.toAddHom a) = 0 :=
    (h.exact _).mpr ⟨a, rfl⟩
  have hlifts : ∀ c : C.carrier, ∃ b : B.carrier, π.toAddHom b = c := h.surj
  choose lift hlift using hlifts
  have hpre (z : FrobH0 C) : ∃ a, ι.toAddHom a = frobSubId B (lift z.1) := by
    apply (h.exact _).mp
    rw [map_lang, hlift]
    exact sub_eq_zero.mpr z.2
  choose boundary hboundary using hpre
  have hCocycle (z : FrobH0 C) : IsCocycle A (boundary z) := by
    apply cocycle_reflect ι h.inj
    rw [hboundary]
    exact cocycle_lang B _
  let δ : FrobH0 C → ContH1 A :=
    fun z => Quotient.mk (contH1Setoid A) ⟨boundary z, hCocycle z⟩
  refine ⟨δ, ?_, ?_, ?_, ?_, h1_exact_at_middle ι π h, h1Map_surjective ι π h⟩
  · intro x y hxy
    exact Subtype.ext (h.inj (congrArg Subtype.val hxy))
  · intro y
    constructor
    · intro hy
      obtain ⟨a, ha⟩ := (h.exact y.1).mp hy
      have hfix : A.frob a = a := h.inj (by rw [ι.comm_frob, ha, y.2])
      exact ⟨⟨a, hfix⟩, Subtype.ext ha⟩
    · rintro ⟨x, hx⟩
      rw [← hx]
      exact hzero x.1
  · intro z
    constructor
    · intro hz
      have hzCoin := congrArg (h1Coin A) hz
      change coin A (boundary z) = 0 at hzCoin
      obtain ⟨a, ha⟩ := (coin_eq_zero_iff A _).mp hzCoin
      let y := lift z.1 - ι.toAddHom a
      have hyFix : B.frob y = y := by
        apply sub_eq_zero.mp
        change frobSubId B (lift z.1 - ι.toAddHom a) = 0
        rw [lang_sub, ← map_lang, ← ha, hboundary, sub_self]
      refine ⟨⟨y, hyFix⟩, Subtype.ext ?_⟩
      change π.toAddHom (lift z.1 - ι.toAddHom a) = z.1
      rw [map_sub, hlift, hzero, sub_zero]
    · rintro ⟨y, hy⟩
      have hyπ : π.toAddHom y.1 = z.1 := congrArg Subtype.val hy
      obtain ⟨a, ha⟩ := (h.exact (lift z.1 - y.1)).mp
        (by rw [map_sub, hlift, hyπ, sub_self])
      apply h1Coin_injective A
      change coin A (boundary z) = 0
      apply (coin_eq_zero_iff A _).mpr
      refine ⟨a, h.inj ?_⟩
      have hyLang : frobSubId B y.1 = 0 := sub_eq_zero.mpr y.2
      rw [hboundary, map_lang, ha, lang_sub, hyLang, sub_zero]
  · intro a
    refine Quotient.inductionOn a ?_
    intro x
    constructor
    · intro hx
      have hxCoin := congrArg (h1Coin B) hx
      change coin B (ι.toAddHom x.1) = 0 at hxCoin
      obtain ⟨b, hb⟩ := (coin_eq_zero_iff B _).mp hxCoin
      have hbFix : C.frob (π.toAddHom b) = π.toAddHom b := by
        apply sub_eq_zero.mp
        change frobSubId C (π.toAddHom b) = 0
        rw [← map_lang, ← hb, hzero]
      let z : FrobH0 C := ⟨π.toAddHom b, hbFix⟩
      obtain ⟨t, ht⟩ := (h.exact (lift z.1 - b)).mp
        (by rw [map_sub, hlift]; exact sub_self _)
      refine ⟨z, h1Coin_injective A ?_⟩
      change coin A (boundary z) = coin A x.1
      apply (coin_eq_iff A _ _).mpr
      refine ⟨t, h.inj ?_⟩
      rw [map_sub, hboundary, hb, map_lang, ht, lang_sub]
    · rintro ⟨z, hz⟩
      rw [← hz]
      apply h1Coin_injective B
      change coin B (ι.toAddHom (boundary z)) = 0
      exact (coin_eq_zero_iff B _).mpr ⟨lift z.1, hboundary z⟩

private theorem restricted_h1_trivial {I : Type*} (M : I → FrobMod)
    (U : ∀ v, IntegralSub (M v)) (hLang : ∀ v, HasLangSurj (U v))
    (hinj : Function.Injective (restrictedCoinvarProj M U hLang))
    (hlocal : ∀ v, ∀ c : ContH1 (M v), c = contH1Zero (M v))
    (c : ContH1 (RestrictedProd M U)) :
    c = contH1Zero (RestrictedProd M U) := by
  refine Quotient.inductionOn c ?_
  intro x
  apply h1Coin_injective (RestrictedProd M U)
  apply hinj
  apply Subtype.ext
  funext v
  exact congrArg (h1Coin (M v)) (hlocal v (contH1Map (evalFrob M U v)
    (Quotient.mk (contH1Setoid (RestrictedProd M U)) x)))

private theorem zmod_example (m : ℕ) (hm : 2 ≤ m) :
    ShortExactFrob (diagZModHom m) (diffZModHom m) ∧
    ∃ c : ContH1 (constZModFrob m), c ≠ contH1Zero (constZModFrob m) := by
  constructor
  · constructor
    · intro x y h
      exact congrArg Prod.fst h
    · intro p
      change p.2 - p.1 = 0 ↔ ∃ x : ZMod m, (x, x) = p
      constructor
      · intro hp
        exact ⟨p.1, Prod.ext rfl (sub_eq_zero.mp hp).symm⟩
      · rintro ⟨a, ha⟩
        rw [← ha]
        exact sub_self a
    · intro a
      exact ⟨(0, a), sub_zero a⟩
  · letI : NeZero m := ⟨by omega⟩
    letI : Fact (1 < m) := ⟨hm⟩
    let M := constZModFrob m
    let x : M.carrier := (1 : ZMod m)
    have hx : m • x = 0 := by
      change m • (1 : ZMod m) = 0
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
    have htor : m • coin M x = 0 := by rw [← map_nsmul, hx, map_zero]
    have hxCocycle := cocycle_of_torsion M x ⟨m, by omega, htor⟩
    refine ⟨Quotient.mk (contH1Setoid M) ⟨x, hxCocycle⟩, ?_⟩
    intro h
    have hcoin := congrArg (h1Coin M) h
    change coin M x = 0 at hcoin
    obtain ⟨t, ht⟩ := (coin_eq_zero_iff M _).mp hcoin
    have htZero : frobSubId M t = 0 := sub_self t
    have hone : (1 : ZMod m) = 0 := ht.trans htZero
    exact (one_ne_zero : (1 : ZMod m) ≠ 0) hone

end OMA.S_mo_120434

open OMA.S_mo_120434 in
theorem OMA.solution : type_of% @OMA.S_mo_120434.main := by
  refine ⟨h1_to_coin_bijective, cohomology_exact, ?_, zmod_example⟩
  intro I M U hLang hE
  obtain ⟨E, hEpos, hE⟩ := hE
  have hproj := restricted_proj_bijective M U hLang hEpos hE
  refine ⟨hproj, ?_⟩
  intro A C ι π h hA hlocal c
  obtain ⟨b, rfl⟩ := h1Map_surjective ι π h hA c
  rw [restricted_h1_trivial M U hLang hproj.1 hlocal b]
  apply h1Coin_injective C
  change coin C (π.toAddHom 0) = 0
  rw [map_zero, map_zero]
