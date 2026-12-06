import OMAReductions.R_oeis_a328416_R1
import Mathlib

/-!
# Every multiplicity from 0 through 100 occurs in A328416

Credit: @follperson and Codex. The coordinating agent (gpt-6.2-astra) proved the
classification of moduli, designed the paired certificates and assembled the proof.
Three Codex agents (gpt-6.1-sol) contributed the finite group classification, the
prime-power classification, the exceptional case, the factor search and the verified
arithmetic and tree checks. Jianing Song posed the conjecture in OEIS A328416.
Sudharsan Rajendiran supplied the formal statement and Vince Gonzalez the reduction.

For odd squarefree k, a finite abelian group of order 4k is of the required type exactly
when it is noncyclic. The proof first enumerates all qualifying moduli using prime powers
whose totients are twice a divisor of k. Each chosen k is a product of distinct primes
from a fixed pool. A divisor pair with one empty prime-power slot contributes nothing.
For each remaining pair, two Lucas certificates establish primality. The computations
below check all pairs, remove duplicate moduli and count the resulting list.

Count one is exceptional. At k = 4 there are six candidates of totient 16. Only modulus
32 has the required unit group. The fourth roots of unity distinguish the others.

Mathematical source: https://oeis.org/A328416
Formal reduction: https://github.com/lefttosolve2/open-math-agents/pull/115185
-/

namespace OMAUnitBridge

noncomputable def complementEquiv {G : Type*} [CommGroup G]
    (H K : Subgroup G) (h : H.IsComplement' K) : H × K ≃* G :=
  MulEquiv.ofBijective
    ({
      toFun := fun x => (x.1 : G) * (x.2 : G)
      map_one' := by simp
      map_mul' := fun x y => by simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]; ac_rfl } : H × K →* G) h

lemma cyclic_of_squarefree_card (G : Type*) [CommGroup G] [Finite G]
    (h : Squarefree (Nat.card G)) : IsCyclic G := by
  let : IsZGroup G := IsZGroup.of_squarefree h
  infer_instance

lemma split_four {G : Type*} [CommGroup G] [Finite G] {k : ℕ}
    (odd : Odd k) (card : Nat.card G = 4*k) :
    ∃ H K : Subgroup G, Nat.card H = 4 ∧ Nat.card K = k ∧ Nonempty (H × K ≃* G) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 2
    (show 2^2 ∣ Nat.card G by rw [card]; exact dvd_mul_right 4 k)
  have hH4 : Nat.card H = 4 := by simpa using hH
  have hi : H.index = k := by
    have eq := H.card_mul_index
    rw [hH4, card] at eq
    omega
  have cop : (Nat.card H).Coprime H.index := by
    rw [hH4, hi]
    exact (Nat.coprime_two_left.mpr odd).pow_left 2
  obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime cop
  refine ⟨H,K,hH4,?_,⟨complementEquiv H K hK⟩⟩
  rw [← hK.symm.index_eq_card, hi]

lemma four_noncyclic {G : Type*} [Group G]
    (card : Nat.card G = 4) (nc : ¬ IsCyclic G) :
    Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  let : IsKleinFour G := ⟨card, (not_isCyclic_iff_exponent_eq_prime Nat.prime_two
    (by simpa using card)).mp nc⟩
  exact IsKleinFour.nonempty_mulEquiv

lemma classification {G : Type*} [CommGroup G] [Finite G] {k : ℕ}
    (odd : Odd k) (sq : Squarefree k) (card : Nat.card G = 4*k) :
    Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod (2*k))) ↔ ¬ IsCyclic G := by
  classical
  have hk : k ≠ 0 := fun h => by simp [h] at odd
  let : NeZero k := ⟨hk⟩
  let : NeZero (2*k) := ⟨Nat.mul_ne_zero (by decide) hk⟩
  constructor
  · rintro ⟨e⟩ hc
    have hc' : IsCyclic (Multiplicative (ZMod 2) × Multiplicative (ZMod (2*k))) :=
      ((e.trans (MulEquiv.prodMultiplicative _ _)).isCyclic).mp hc
    have cop := (Group.isCyclic_prod_iff.mp hc').2.2
    simp [Nat.odd_iff] at cop
  · intro nc
    obtain ⟨H,K,hH,hK,⟨e⟩⟩ := split_four odd card
    let : IsCyclic K := cyclic_of_squarefree_card K (hK.symm ▸ sq)
    have cop : (Nat.card H).Coprime (Nat.card K) := by
      rw [hH,hK]
      exact (Nat.coprime_two_left.mpr odd).pow_left 2
    have hnc : ¬ IsCyclic H := by
      intro hcyc
      have hp : IsCyclic (H × K) := Group.isCyclic_prod_iff.mpr ⟨hcyc,inferInstance,cop⟩
      exact nc (e.isCyclic.mp hp)
    obtain ⟨h⟩ := four_noncyclic hH hnc
    let a := h.trans (MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2))
    let b : K ≃* Multiplicative (ZMod k) :=
      mulEquivOfCyclicCardEq (by simpa using hK)
    let : IsCyclic (Multiplicative (ZMod 2) × Multiplicative (ZMod k)) :=
      Group.isCyclic_prod_iff.mpr ⟨inferInstance,inferInstance,by simpa using Nat.coprime_two_left.mpr odd⟩
    let c : (Multiplicative (ZMod 2) × Multiplicative (ZMod k)) ≃*
        Multiplicative (ZMod (2*k)) := mulEquivOfCyclicCardEq (by simp)
    exact ⟨e.symm.trans ((MulEquiv.prodCongr a b).trans
      ((MulEquiv.prodAssoc).trans ((MulEquiv.prodCongr (MulEquiv.refl _) c).trans
        (MulEquiv.prodMultiplicative _ _).symm)))⟩

end OMAUnitBridge

namespace UnitCounts

def Slot (d s : ℕ) : Prop :=
  ∃ p a : ℕ, p.Prime ∧ Odd p ∧ s = p^(a+1) ∧ p^a * (p-1) = 2*d

def Shape (k m : ℕ) : Prop :=
  (∃ s, Slot k s ∧ m = 4*s) ∨
  (∃ d e s t : ℕ, d*e = k ∧ Slot d s ∧ Slot e t ∧ s.Coprime t ∧
    (m = s*t ∨ m = 2*(s*t)))

theorem slot_data {d s : ℕ} (h : Slot d s) :
    Odd s ∧ 1 < s ∧ s.totient = 2*d := by
  obtain ⟨p,a,hp,hodd,rfl,hval⟩ := h
  exact ⟨hodd.pow, one_lt_pow₀ hp.one_lt (by omega), (Nat.totient_prime_pow_succ hp a).trans hval⟩

private theorem even_phi {n : ℕ} (ho : Odd n) (h1 : 1 < n) : Even n.totient := by
  rw [← Nat.not_odd_iff_even, Nat.odd_totient_iff]
  obtain ⟨w,hw⟩ := ho
  omega

private theorem single_slot {s d : ℕ} (ho : Odd s) (hd : Odd d) (hφ : s.totient = 2*d) :
    Slot d s := by
  induction s using Nat.recOnPosPrimePosCoprime generalizing d with
  | zero => simp at ho
  | one => simp at hφ; omega
  | prime_pow p a hp ha =>
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    exact ⟨p,a,hp,ho.of_dvd_nat (dvd_pow_self _ (by omega)),rfl, (Nat.totient_prime_pow_succ hp a).symm.trans hφ⟩
  | coprime a b ha hb hab _ _ =>
    obtain ⟨a', ha'⟩ := even_phi (ho.of_dvd_nat (dvd_mul_right a b)) ha
    obtain ⟨b', hb'⟩ := even_phi (ho.of_dvd_nat (dvd_mul_left b a)) hb
    rw [Nat.totient_mul hab,ha',hb'] at hφ
    have h4 : 4 ∣ 2*d := ⟨a'*b', by rw [←hφ]; ring⟩
    obtain ⟨v,hv⟩ := hd
    obtain ⟨w,hw⟩ := h4
    omega

private theorem pair_of_odd {k m : ℕ} (hk : Odd k) (hm : Odd m) (hφ : m.totient = 4*k)
    (hnc : ¬IsCyclic (ZMod m)ˣ) :
    ∃ d e s t : ℕ, d*e=k ∧ Slot d s ∧ Slot e t ∧ s.Coprime t ∧ m=s*t := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hm
  | one => exact False.elim (hnc (by infer_instance))
  | prime_pow p a hp ha =>
    exact False.elim (hnc ((ZMod.isCyclic_units_iff_of_odd hm).mpr
      ⟨p,a,hp,hm.of_dvd_nat (dvd_pow_self _ ha.ne'),rfl⟩))
  | coprime s t hs ht hst _ _ =>
    have hso := hm.of_dvd_nat (dvd_mul_right s t)
    have hto := hm.of_dvd_nat (dvd_mul_left t s)
    obtain ⟨d,hd⟩ := even_phi hso hs
    obtain ⟨e,he⟩ := even_phi hto ht
    have hd' : s.totient = 2*d := by omega
    have he' : t.totient = 2*e := by omega
    rw [Nat.totient_mul hst,hd',he'] at hφ
    have hde : d*e = k := by nlinarith only [hφ]
    have hodd : Odd (d*e) := hde.symm ▸ hk
    exact ⟨d,e,s,t,hde,single_slot hso (hodd.of_dvd_nat (dvd_mul_right d e)) hd',
      single_slot hto (hodd.of_dvd_nat (dvd_mul_left e d)) he',hst,rfl⟩

theorem phi_iff_shape {k m : ℕ} (hk : Odd k) (hk1 : 1<k) :
    (0 < m ∧ m.totient=4*k ∧ ¬IsCyclic (ZMod m)ˣ) ↔ Shape k m := by
  constructor
  · rintro ⟨hm,hφ,hnc⟩
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨r,rfl⟩ := even_iff_two_dvd.mp he
      rcases Nat.even_or_odd r with he' | ho'
      · obtain ⟨s,rfl⟩ := even_iff_two_dvd.mp he'
        have he2 : Even (2*s) := ⟨s, by omega⟩
        rw [Nat.totient_two_mul_of_even he2] at hφ
        rcases Nat.even_or_odd s with hes | hos
        · rw [Nat.totient_two_mul_of_even hes] at hφ
          have heq : s.totient=k := by omega
          have hs1 := (Nat.odd_totient_iff_eq_one.mp (heq.symm ▸ hk))
          omega
        · rw [Nat.totient_two_mul_of_odd hos] at hφ
          exact Or.inl ⟨s, single_slot hos hk (by omega), by ring⟩
      · rw [Nat.totient_two_mul_of_odd ho'] at hφ
        obtain ⟨d,e,s,t,hde,hs,ht,hc,hr⟩ := pair_of_odd hk ho' hφ
          (fun h => hnc ((ZMod.isCyclic_units_two_mul_iff_of_odd _ ho').mpr h))
        exact Or.inr ⟨d,e,s,t,hde,hs,ht,hc,Or.inr (by rw [hr])⟩
    · obtain ⟨d,e,s,t,hde,hs,ht,hc,hr⟩ := pair_of_odd hk ho hφ hnc
      exact Or.inr ⟨d,e,s,t,hde,hs,ht,hc,Or.inl hr⟩
  · rintro (⟨s,hs,rfl⟩ | ⟨d,e,s,t,hde,hs,ht,hc,hm⟩)
    · obtain ⟨ho,hpos,hφ⟩ := slot_data hs
      refine ⟨by positivity, ?_, ?_⟩
      · have h4 : Nat.Coprime 4 s := by simpa using (Nat.coprime_two_left.mpr ho).pow_left 2
        rw [Nat.totient_mul h4,hφ,show Nat.totient 4 = 2 by decide]
        ring
      · rw [ZMod.isCyclic_units_four_mul_iff]
        omega
    · obtain ⟨hso,hsp,hφs⟩ := slot_data hs
      obtain ⟨hto,htp,hφt⟩ := slot_data ht
      have hn : ¬IsCyclic (ZMod (s*t))ˣ :=
        ZMod.not_isCyclic_units_of_mul_coprime _ _ hso (by omega) hto (by omega) hc
      have hφ : (s*t).totient = 4*k := by rw [Nat.totient_mul hc,hφs,hφt,← hde]; ring
      rcases hm with rfl | rfl
      · exact ⟨by positivity,hφ,hn⟩
      · exact ⟨by positivity,(Nat.totient_two_mul_of_odd (hso.mul hto)).trans hφ,
          fun h => hn ((ZMod.isCyclic_units_two_mul_iff_of_odd _ (hso.mul hto)).mp h)⟩
end UnitCounts

namespace UnitCounts

/-- The graph of A328412 on odd squarefree parameters is the explicit modulus shape. -/
theorem units_iff_shape {k m : ℕ} (ho : Odd k) (hs : Squarefree k) (hk : 1 < k) :
    (0 < m ∧ Nonempty ((ZMod m)ˣ ≃* Multiplicative (ZMod 2 × ZMod (2*k)))) ↔ Shape k m := by
  rw [← phi_iff_shape ho hk]
  by_cases hm : 0 < m
  · let : NeZero m := ⟨hm.ne'⟩
    let : NeZero (2*k) := ⟨by omega⟩
    have card : Nat.card (ZMod m)ˣ = m.totient := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    constructor
    · rintro ⟨_, ⟨e⟩⟩
      have h := Nat.card_congr e.toEquiv
      have ht : Nat.card (Multiplicative (ZMod 2 × ZMod (2*k))) = 4*k := by
        simp [Nat.card_eq_fintype_card]; omega
      have hg := h.trans ht
      exact ⟨hm, card.symm.trans hg, (OMAUnitBridge.classification ho hs hg).mp ⟨e⟩⟩
    · rintro ⟨_, hc, hnc⟩
      exact ⟨hm, (OMAUnitBridge.classification ho hs (card.trans hc)).mpr hnc⟩
  · simp [hm]

theorem count_shape {k : ℕ} (ho : Odd k) (hs : Squarefree k) (hk : 1 < k) :
    OMA.S_oeis_a328416.numSol k = {m : ℕ | Shape k m}.ncard := by
  unfold OMA.S_oeis_a328416.numSol
  congr 1
  ext m
  exact units_iff_shape ho hs hk

end UnitCounts

namespace UnitCounts

/-- Divisors inherit the hypotheses needed for the prime-power slot classification. -/
theorem slot_hypotheses_of_dvd {d k : ℕ} (hdk : d ∣ k) (hkodd : Odd k)
    (hksq : Squarefree k)
    (hkprime : ∀ p : ℕ, p.Prime → p ∣ k → p = 3 ∨ p % 4 = 1) :
    Odd d ∧ Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → p = 3 ∨ p % 4 = 1 :=
  ⟨hkodd.of_dvd_nat hdk, hksq.squarefree_of_dvd hdk,
    fun p hp hpd => hkprime p hp (hpd.trans hdk)⟩

/-- Higher prime powers contribute only the exceptional slot 9 at divisor 3. -/
theorem slot_iff {d s : ℕ} (hdodd : Odd d) (hdsq : Squarefree d)
    (hdprime : ∀ p : ℕ, p.Prime → p ∣ d → p = 3 ∨ p % 4 = 1) :
    Slot d s ↔ (Nat.Prime (2*d+1) ∧ s=2*d+1) ∨ (d=3 ∧ s=9) := by
  constructor
  · rintro ⟨p,a,hp,hpodd,hs,he⟩
    by_cases ha : a = 0
    · subst a
      simp only [pow_zero, one_mul] at he
      have hpe : p = 2*d+1 := by have := hp.two_le; omega
      left
      simpa [hpe] using And.intro hp hs
    · have hpos : 0 < a := Nat.pos_of_ne_zero ha
      have hpd : p ∣ d := by
        have hdvd : p ∣ 2*d := by
          rw [← he]
          exact dvd_mul_of_dvd_left (dvd_pow_self p ha) _
        rcases hp.dvd_mul.mp hdvd with htwo | hd
        · have hpeq : p = 2 := (Nat.dvd_prime Nat.prime_two).mp htwo |>.resolve_left hp.ne_one
          subst p
          norm_num [Nat.odd_iff] at hpodd
        · exact hd
      have hp3 : p = 3 := by
        rcases hdprime p hp hpd with h | hmod
        · exact h
        · have hm : (p-1) % 4 = 0 := by omega
          have h := congrArg (fun n : ℕ => n % 4) he
          have hdmod := Nat.odd_iff.mp hdodd
          rw [Nat.mul_mod, hm, mul_zero, Nat.zero_mod] at h
          omega
      subst p
      have hde : d = 3^a := by norm_num at he; omega
      have hpow : Squarefree (3^a : ℕ) := hde ▸ hdsq
      have hexp := hpow.eq_zero_or_one_of_pow_of_not_isUnit (by norm_num)
      have ha1 : a=1 := hexp.resolve_left ha
      right
      simpa [ha1] using And.intro hde hs
  · rintro (⟨hp,rfl⟩ | ⟨rfl,rfl⟩)
    · refine ⟨2*d+1,0,hp,?_,by simp,?_⟩
      · rw [Nat.odd_iff]; omega
      · simp
    · exact ⟨3,1,by norm_num,by decide,by norm_num,by norm_num⟩

end UnitCounts

namespace UnitCounts

/-- Each prime factor is assigned to exactly one side. -/
def splits : List ℕ → List (ℕ × ℕ)
  | [] => [(1,1)]
  | p :: ps => (splits ps).flatMap fun q => [(p*q.1,q.2),(q.1,p*q.2)]

lemma mem_splits {ps : List ℕ} (hp : ∀ p ∈ ps, Nat.Prime p) (d e : ℕ) :
    (d,e) ∈ splits ps ↔ d*e = ps.prod := by
  induction ps generalizing d e with
  | nil => simp [splits, mul_eq_one]
  | cons p ps ih =>
    have prime : Nat.Prime p := hp p (by simp)
    have tail : ∀ q ∈ ps, Nat.Prime q := fun q hq => hp q (by simp [hq])
    simp only [splits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, List.prod_cons]
    constructor
    · rintro ⟨⟨a,b⟩, hab, h | h⟩
      · rcases h with ⟨hd,he⟩
        rw [hd,he]
        have := (ih tail a b).mp hab
        simpa [Nat.mul_assoc] using congrArg (p * ·) this
      · rcases h with ⟨hd,he⟩
        rw [hd,he]
        have := (ih tail a b).mp hab
        simpa [Nat.mul_assoc, Nat.mul_left_comm] using congrArg (p * ·) this
    · intro h
      have pdvd : p ∣ d*e := by rw [h]; exact dvd_mul_right p ps.prod
      rcases prime.dvd_mul.mp pdvd with hd | he
      · obtain ⟨a, rfl⟩ := hd
        refine ⟨(a,e), (ih tail a e).mpr ?_, Or.inl ⟨rfl,rfl⟩⟩
        apply Nat.eq_of_mul_eq_mul_left prime.pos
        simpa [Nat.mul_assoc] using h
      · obtain ⟨b, rfl⟩ := he
        refine ⟨(d,b), (ih tail d b).mpr ?_, Or.inr ⟨rfl,rfl⟩⟩
        apply Nat.eq_of_mul_eq_mul_left prime.pos
        simpa [Nat.mul_assoc, Nat.mul_left_comm] using h

end UnitCounts

namespace UnitCounts

def powMod (a e n : ℕ) : ℕ :=
  if he : e = 0 then 1 % n else
    let x := powMod a (e / 2) n
    if e % 2 = 0 then x * x % n else x * x * a % n
termination_by e
decreasing_by omega

theorem powMod_zero (a n : ℕ) : powMod a 0 n = 1 % n := by
  rw [powMod]
  simp

theorem powMod_correct (a e n : ℕ) : powMod a e n = a ^ e % n := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powMod]
    split_ifs with he hp
    · subst e; simp
    · rw [ih (e / 2) (by omega)]
      have h : e = e / 2 + e / 2 := by omega
      calc
        _ = (a ^ (e/2) * a ^ (e/2)) % n := by exact (Nat.mul_mod (a^(e/2)) (a^(e/2)) n).symm
        _ = a ^ e % n := by congr 1; rw [← pow_add, ← h]
    · rw [ih (e / 2) (by omega)]
      have h : e = (e / 2 + e / 2) + 1 := by omega
      calc
        _ = (a ^ (e/2) * a ^ (e/2) * a) % n := by simp only [Nat.mul_mod, Nat.mod_mod]
        _ = a ^ e % n := by congr 1; rw [← pow_add, ← pow_succ, ← h]

theorem cast_powMod (a e n : ℕ) : (powMod a e n : ZMod n) = (a : ZMod n) ^ e := by
  rw [powMod_correct]
  simp

theorem factor_mem {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hfs : ∀ p ∈ fs, p.Prime) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => simp at hd; exact (hq.ne_one hd).elim
  | cons p ps ih =>
    simp only [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have hp := hfs p (by simp)
      have eq : p = q := (hp.dvd_iff_eq hq.ne_one).mp h
      simp [eq]
    · exact List.mem_cons_of_mem p (ih (fun z hz => hfs z (by simp [hz])) h)

/-- A binary modular exponentiation certificate for the Lucas criterion. -/
def lucasCheck (n a : ℕ) (fs : List ℕ) : Bool :=
  powMod a (n - 1) n == 1 && fs.all (fun p => powMod a ((n - 1) / p) n != 1)

theorem lucasCheck_sound (n a : ℕ) (fs : List ℕ)
    (hprod : fs.prod = n - 1) (hfs : ∀ p ∈ fs, p.Prime)
    (hc : lucasCheck n a fs = true) : n.Prime := by
  simp only [lucasCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    bne_iff_ne] at hc
  apply lucas_primality n (a : ZMod n)
  · have h := congrArg (fun z : ℕ => (z : ZMod n)) hc.1
    simpa only [cast_powMod, Nat.cast_one] using h
  · intro q hq hqd
    have hm : q ∈ fs := factor_mem hq fs hfs (hprod ▸ hqd)
    intro heq
    have hn : n ≠ 1 := by
      intro h; subst n
      have hh := hc.1
      simp only [show 1 - 1 = (0 : ℕ) from rfl, powMod_zero] at hh
      norm_num at hh
    have hn0 : n ≠ 0 := by
      intro h; subst n
      have hh := hc.2 q hm
      simp only [show 0 - 1 = (0 : ℕ) from rfl, Nat.zero_div, powMod_zero] at hh
      norm_num at hh
    have hl : powMod a ((n - 1) / q) n < n := by
      rw [powMod_correct]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)
    have hv := congrArg ZMod.val (cast_powMod a ((n - 1) / q) n |>.trans heq)
    have : powMod a ((n - 1) / q) n = 1 := by
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hl, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < n)] using hv
    exact hc.2 q hm this


def factorPool : List ℕ :=
  [2,3,5,13,17,29,37,41,53,61,73,89,97,101,109,113,137,149,157,173]

set_option maxRecDepth 10000 in
theorem factorPool_prime : ∀ p ∈ factorPool, p.Prime := by decide

def candidateFactors (n : ℕ) : List ℕ := factorPool.filter (fun p => (n - 1) % p == 0)

def fermatCheck (n a : ℕ) : Bool :=
  a % n != 0 && powMod a (n - 1) n != 1

theorem fermatCheck_sound (n a : ℕ) (hn : 1 < n)
    (hc : fermatCheck n a = true) : ¬ n.Prime := by
  simp only [fermatCheck, Bool.and_eq_true, bne_iff_ne] at hc
  intro hp
  let : Fact n.Prime := ⟨hp⟩
  have ha : (a : ZMod n) ≠ 0 := by
    intro hz
    exact hc.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a n).mp hz))
  have he := ZMod.pow_card_sub_one_eq_one ha
  have hv := congrArg ZMod.val ((cast_powMod a (n - 1) n).trans he)
  have hl : powMod a (n - 1) n < n := by
    rw [powMod_correct]; exact Nat.mod_lt _ (by omega)
  have hv' : powMod a (n - 1) n = 1 := by
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hl,
      ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] using hv
  exact hc.2 hv'

/-- A supplied single-base certificate avoids searching for a Lucas base. For a
negative decision, `a` is either a proper divisor or a Fermat witness base. -/
def certificateCheck (n : ℕ) (b : Bool) (a : ℕ) : Bool :=
  if b then (candidateFactors n).prod == n - 1 && lucasCheck n a (candidateFactors n)
  else (decide (1 < a) && decide (a < n) && n % a == 0) ||
    (decide (1 < n) && fermatCheck n a)

theorem certificateCheck_sound (n : ℕ) (b : Bool) (a : ℕ)
    (h : certificateCheck n b a = true) : n.Prime ↔ b = true := by
  cases b with
  | true =>
    change ((candidateFactors n).prod == n - 1 && lucasCheck n a (candidateFactors n)) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hp := lucasCheck_sound n a (candidateFactors n) h.1
      (fun p hp => factorPool_prime p (List.mem_of_mem_filter hp)) h.2
    exact iff_of_true hp rfl
  | false =>
    change ((decide (1 < a) && decide (a < n) && n % a == 0) ||
      (decide (1 < n) && fermatCheck n a)) = true at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    simp only [Bool.false_eq_true, iff_false]
    rcases h with ⟨⟨ha, han⟩, hdiv⟩ | ⟨hn,hf⟩
    · intro hp
      rcases hp.eq_one_or_self_of_dvd a (Nat.dvd_of_mod_eq_zero hdiv) with h1 | heq <;> omega
    · exact fermatCheck_sound n a hn hf

end UnitCounts

namespace UnitCounts

/-- Reading prime divisors and squarefreeness from a factorization avoids factoring the product. -/
theorem factor_list_hypotheses {ps : List ℕ} (hp : ∀ p ∈ ps, Nat.Prime p) (hn : ps.Nodup)
    (he : ∀ p ∈ ps, p = 3 ∨ p % 4 = 1) :
    Odd ps.prod ∧ Squarefree ps.prod ∧
      ∀ q : ℕ, q.Prime → q ∣ ps.prod → q = 3 ∨ q % 4 = 1 := by
  refine ⟨?_, ?_, fun q hq hd => he q (factor_mem hq ps hp hd)⟩
  · induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.prod_cons, Nat.odd_mul]
      have h := he p (by simp)
      exact ⟨Nat.odd_iff.mpr (by omega), ih (fun q h => hp q (by simp [h]))
        (List.nodup_cons.mp hn).2 (fun q h => he q (by simp [h]))⟩
  · induction ps with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨hne,ht⟩ := List.nodup_cons.mp hn
      have hprime := hp p (by simp)
      have htail : ∀ q ∈ ps, Nat.Prime q := fun q h => hp q (by simp [h])
      have hcop : p.Coprime ps.prod :=
        hprime.coprime_iff_not_dvd.mpr (fun h => hne (factor_mem hprime ps htail h))
      rw [List.prod_cons, Nat.squarefree_mul hcop]
      exact ⟨hprime.squarefree, ih htail ht (fun q h => he q (by simp [h]))⟩

end UnitCounts

namespace UnitCounts

/-- Elementary totient bound. The factor two is only needed at an even modulus.
The same odd/even bound appears in the project's reduction of Erdős 694:
https://github.com/lefttosolve2/open-math-agents/blob/23e87db405465498ddc674904f9b2640ded11096/reductions/Erdos694.erdos_694.R2.lean -/
theorem totient_bound (m : ℕ) :
    m ≤ 2*m.totient^2 ∧ (Odd m → m ≤ m.totient^2) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p a hp ha =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    rw [Nat.totient_prime_pow_succ hp, pow_succ]
    have hpos : 1 ≤ p^j := Nat.one_le_pow _ _ hp.pos
    by_cases h : p = 2
    · subst p
      simp only [Nat.reduceSub, mul_one]
      constructor
      · nlinarith [Nat.mul_le_mul_left (2^j) hpos]
      · intro ho
        exact (show ¬ Odd (2:ℕ) by decide) ((Nat.odd_mul.mp ho).2) |>.elim
    · have h3 : 3 ≤ p := by have := hp.two_le; omega
      have h : p ≤ (p-1)^2 := by
        have he : p = (p-1)+1 := by omega
        have hf : 2 ≤ p-1 := by omega
        nlinarith [Nat.mul_le_mul_right (p-1) hf]
      have h' : p^j*p ≤ (p^j*(p-1))^2 := by
        calc
          _ ≤ p^j*(p-1)^2 := Nat.mul_le_mul_left _ h
          _ ≤ (p^j)^2*(p-1)^2 := by
            apply Nat.mul_le_mul_right
            nlinarith [Nat.mul_le_mul_left (p^j) hpos]
          _ = _ := by ring
      exact ⟨by omega, fun _ => h'⟩
  | coprime a b _ _ hc ha hb =>
    rw [Nat.totient_mul hc, mul_pow]
    constructor
    · rcases Nat.even_or_odd a with hae | hao
      · have hbo : Odd b := (Nat.coprime_two_left.mp
            (hc.coprime_dvd_left hae.two_dvd))
        calc
          a*b ≤ (2*a.totient^2)*b.totient^2 := Nat.mul_le_mul ha.1 (hb.2 hbo)
          _ = _ := by ring
      · calc
          a*b ≤ a.totient^2*(2*b.totient^2) := Nat.mul_le_mul (ha.2 hao) hb.1
          _ = _ := by ring
    · intro ho
      exact Nat.mul_le_mul (ha.2 (Nat.odd_mul.mp ho).1) (hb.2 (Nat.odd_mul.mp ho).2)

end UnitCounts

namespace UnitFour

abbrev Target := Multiplicative (ZMod 2 × ZMod 8)

def five : (ZMod 32)ˣ := ⟨5,13,by decide,by decide⟩

def toUnits : Target →* (ZMod 32)ˣ where
  toFun x := (-1) ^ x.toAdd.1.val * five ^ x.toAdd.2.val
  map_one' := by decide
  map_mul' := by decide +kernel

lemma toUnits_bijective : Function.Bijective toUnits := by decide +kernel

noncomputable def equiv32 : (ZMod 32)ˣ ≃* Target :=
  (MulEquiv.ofBijective toUnits toUnits_bijective).symm

/-- Number of fourth roots of the identity in a finite group. -/
def fourthRoots (G : Type*) [Group G] [Fintype G] [DecidableEq G] : ℕ := (Finset.univ.filter (fun x : G => x^4 = 1)).card

lemma fourthRoots_congr {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (e : G ≃* H) : fourthRoots G = fourthRoots H := by
  classical
  apply Finset.card_equiv e.toEquiv
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change x^4=1 ↔ (e x)^4=1
  rw [← map_pow e, ← map_one e]
  exact e.injective.eq_iff.symm

lemma target_fourthRoots : fourthRoots Target = 8 := by decide +kernel

lemma roots17 : fourthRoots (ZMod 17)ˣ ≠ 8 := by decide +kernel
lemma roots34 : fourthRoots (ZMod 34)ˣ ≠ 8 := by decide +kernel
lemma roots40 : fourthRoots (ZMod 40)ˣ ≠ 8 := by decide +kernel
lemma roots48 : fourthRoots (ZMod 48)ˣ ≠ 8 := by decide +kernel
lemma roots60 : fourthRoots (ZMod 60)ˣ ≠ 8 := by decide +kernel

set_option maxRecDepth 4096 in
private theorem totient16_divisor {m : ℕ} (hm : m.totient = 16) : m ∣ 8160 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd 8160 m).2
  intro p n hp hpn
  cases n with
  | zero => simp
  | succ k =>
    have ht := Nat.totient_dvd_of_dvd hpn
    rw [Nat.totient_prime_pow hp (by omega : 0 < k + 1), hm] at ht
    have hbound : p ^ k * (p - 1) ≤ 16 := Nat.le_of_dvd (by omega) ht
    have hpminus : p - 1 ≤ p ^ k * (p - 1) := by
      nlinarith [Nat.one_le_pow k p hp.pos]
    have hpeq : p - 1 + 1 = p := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hp.pos)
    have hpbound : p ≤ 17 := by
      have htmp : p - 1 + 1 ≤ 17 := Nat.add_le_add_right (hpminus.trans hbound) 1
      simpa [hpeq] using htmp
    have hkbound : k ≤ 4 := by
      have hpow : 2 ^ k ≤ 16 := by
        calc
          2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
          _ ≤ p ^ k * (p - 1) := by
            simpa using Nat.mul_le_mul_left (p ^ k) (show 1 ≤ p - 1 by
              have hpp := Nat.sub_le_sub_right hp.two_le 1
              simpa using hpp)
          _ ≤ 16 := hbound
      have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hpow
      norm_num at hlog
      exact hlog
    have hpm : p - 1 ∣ 16 := by
      have hd : p - 1 ∣ p ^ k * (p - 1) := ⟨p ^ k, by ring⟩
      exact hd.trans ht
    have hpClass : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 17 := by
      interval_cases p
      all_goals norm_num at hp
      all_goals norm_num at hpm
      all_goals norm_num
    rcases hpClass with rfl | rfl | rfl | rfl
    all_goals interval_cases k
    all_goals norm_num at ht
    all_goals norm_num
set_option maxRecDepth 4096 in
lemma candidates {m : ℕ} (h : m.totient = 16) (bound : m ≤ 512) :
    m = 17 ∨ m = 32 ∨ m = 34 ∨ m = 40 ∨ m = 48 ∨ m = 60 := by
  classical
  let D : Finset ℕ := [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 17, 20, 24, 30, 32, 34, 40, 48, 51, 60, 68, 80, 85, 96, 102, 120, 136, 160, 170, 204, 240, 255, 272, 340, 408, 480, 510].toFinset
  have cert : ∀ x : {x : ℕ // x ∈ D},
      x.val.totient = 16 →
        x.val = 17 ∨ x.val = 32 ∨ x.val = 34 ∨
          x.val = 40 ∨ x.val = 48 ∨ x.val = 60 := by
    decide +kernel
  have hdiv := totient16_divisor h
  have hx : m ∈ D := by
    interval_cases m
    all_goals norm_num at hdiv
    all_goals decide
  exact cert ⟨m, hx⟩ h

lemma solution_iff (bound : ∀ m : ℕ, 0 < m → m.totient = 16 → m ≤ 512) (m : ℕ) :
    (0 < m ∧ Nonempty ((ZMod m)ˣ ≃* Target)) ↔ m = 32 := by
  constructor
  · rintro ⟨hm,⟨e⟩⟩
    let : NeZero m := ⟨Nat.ne_of_gt hm⟩
    have card : m.totient = 16 := by
      simpa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using Nat.card_congr e.toEquiv
    have roots : fourthRoots (ZMod m)ˣ = 8 := (fourthRoots_congr e).trans target_fourthRoots
    rcases candidates card (bound m hm card) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (roots17 roots).elim
    · rfl
    · exact (roots34 roots).elim
    · exact (roots40 roots).elim
    · exact (roots48 roots).elim
    · exact (roots60 roots).elim
  · rintro rfl
    exact ⟨by decide,⟨equiv32⟩⟩

lemma count_eq_one (bound : ∀ m : ℕ, 0 < m → m.totient = 16 → m ≤ 512) :
    {m : ℕ | 0 < m ∧ Nonempty ((ZMod m)ˣ ≃* Multiplicative (ZMod 2 × ZMod 8))}.ncard = 1 := by
  have seteq : {m : ℕ | 0 < m ∧ Nonempty ((ZMod m)ˣ ≃* Target)} = {32} := by
    ext m
    exact solution_iff bound m
  rw [seteq]
  simp

end UnitFour

namespace UnitCounts

theorem count_one : OMA.S_oeis_a328416.numSol 4 = 1 := by
  apply UnitFour.count_eq_one
  intro m _ h
  have hbound := (totient_bound m).1
  simpa [h] using hbound

end UnitCounts

namespace UnitCounts

/-- For a failed primality test, codes 52 and 53 give a Fermat base.
Larger codes index a list of potential small factors. Each decoded answer is checked. -/
def rejectBase (c : ℕ) : ℕ :=
  if c < 54 then c-50 else
    (#[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,
       107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199] :
      Array ℕ)[c-54]?.getD 0

def oneTest (d c : ℕ) : Bool :=
  if c < 52 then certificateCheck (2*d+1) true c
  else certificateCheck (2*d+1) false (rejectBase c)

def slotBits (d : ℕ) (b : Bool) : List ℕ :=
  (if b then [2*d+1] else []) ++ (if d=3 then [9] else [])

private theorem bits_exact {d s : ℕ} {b : Bool}
    (hclass : Slot d s ↔ ((2*d+1).Prime ∧ s=2*d+1) ∨ (d=3 ∧ s=9))
    (h : (2*d+1).Prime ↔ b=true) :
    s ∈ slotBits d b ↔ Slot d s := by
  rw [hclass, h]
  cases b <;> by_cases hd : d=3 <;> simp [slotBits, hd]

theorem single_exact {d s c : ℕ}
    (hclass : Slot d s ↔ ((2*d+1).Prime ∧ s=2*d+1) ∨ (d=3 ∧ s=9))
    (ht : oneTest d c = true) :
    s ∈ slotBits d (decide (c<52)) ↔ Slot d s := by
  apply bits_exact hclass
  unfold oneTest at ht
  split_ifs at ht with h
  · simpa [h] using certificateCheck_sound _ true _ ht
  · simpa [h] using certificateCheck_sound _ false _ ht

def Both (d e m : ℕ) : Prop :=
  ∃ s t, Slot d s ∧ Slot e t ∧ s.Coprime t ∧ (m=s*t ∨ m=2*(s*t))

/-- A single empty slot excludes a whole divisor pair. Only the contributing pairs
require primality certificates on both sides. -/
def pairTest (d e c : ℕ) : Bool :=
  if c < 100 then decide (d ≠ 3) && certificateCheck (2*d+1) false (rejectBase c)
  else if c < 200 then decide (e ≠ 3) && certificateCheck (2*e+1) false (rejectBase (c-100))
  else certificateCheck (2*d+1) true ((c-200)%52) &&
       certificateCheck (2*e+1) true ((c-200)/52)

def pairValues (d e c : ℕ) : List ℕ :=
  if c < 200 then [] else
    (slotBits d true).flatMap fun s => (slotBits e true).flatMap fun t =>
      if s.Coprime t then [s*t, 2*(s*t)] else []

theorem pair_exact {d e m c : ℕ}
    (hd : ∀ s, Slot d s ↔ ((2*d+1).Prime ∧ s=2*d+1) ∨ (d=3 ∧ s=9))
    (he : ∀ s, Slot e s ↔ ((2*e+1).Prime ∧ s=2*e+1) ∨ (e=3 ∧ s=9))
    (ht : pairTest d e c = true) : m ∈ pairValues d e c ↔ Both d e m := by
  unfold pairTest at ht
  split_ifs at ht with h1 h2
  · simp only [Bool.and_eq_true] at ht
    obtain ⟨hn,hf⟩ := ht
    have hnp := (certificateCheck_sound _ false _ hf).not.mpr (by decide)
    have hne := of_decide_eq_true hn
    simp only [pairValues, if_pos (show c<200 by omega), List.not_mem_nil, false_iff, Both]
    rintro ⟨s,t,hs,_,_,_⟩
    exact ((hd s).mp hs).elim (fun h => hnp h.1) (fun h => hne h.1)
  · simp only [Bool.and_eq_true] at ht
    obtain ⟨hn,hf⟩ := ht
    have hnp := (certificateCheck_sound _ false _ hf).not.mpr (by decide)
    have hne := of_decide_eq_true hn
    simp only [pairValues, if_pos h2, List.not_mem_nil, false_iff, Both]
    rintro ⟨s,t,_,hs,_,_⟩
    exact ((he t).mp hs).elim (fun h => hnp h.1) (fun h => hne h.1)
  · simp only [Bool.and_eq_true] at ht
    obtain ⟨hl,hr⟩ := ht
    have dl (s : ℕ) := bits_exact (hd s) (certificateCheck_sound _ true _ hl)
    have dr (t : ℕ) := bits_exact (he t) (certificateCheck_sound _ true _ hr)
    simp only [pairValues, if_neg h2, List.mem_flatMap, dl, dr, Both]
    constructor
    · rintro ⟨s,hs,t,ht,h⟩
      split_ifs at h with hc
      · exact ⟨s,t,hs,ht,hc,by simpa using h⟩
      · cases h
    · rintro ⟨s,t,hs,ht,hc,h⟩
      exact ⟨s, hs, t, ht, by rw [if_pos hc]; simpa using h⟩

end UnitCounts

namespace UnitCounts

/-- Depth-first certificate verification. Each internal node carries only three naturals. -/
def treeCheck (word : ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], d, e, i => pairTest d e (word i)
  | p :: ps, d, e, i =>
      treeCheck word ps (p*d) e i &&
      treeCheck word ps d (p*e) (i + 2^ps.length)

/-- Only genuine outputs are retained; no intermediate list of all divisor pairs is built. -/
def treeValues (word : ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ → List ℕ
  | [], d, e, i => pairValues d e (word i)
  | p :: ps, d, e, i =>
      treeValues word ps (p*d) e i ++
      treeValues word ps d (p*e) (i + 2^ps.length)

/-- A check can be split into two independently certified subtrees. -/
lemma treeCheck_cons {word : ℕ → ℕ} {p : ℕ} {ps : List ℕ} {d e i : ℕ} :
    treeCheck word (p::ps) d e i = true ↔
      treeCheck word ps (p*d) e i = true ∧
      treeCheck word ps d (p*e) (i+2^ps.length) = true := by
  simp only [treeCheck, Bool.and_eq_true]

/-- Bounded-size chunks of a depth-first tree check, for compact certificates. -/
def treeCheckChunks (word : ℕ → ℕ) : ℕ → List ℕ → ℕ → ℕ → ℕ → List Bool
  | 0, ps, d, e, i => [treeCheck word ps d e i]
  | Nat.succ _, [], d, e, i => [treeCheck word [] d e i]
  | Nat.succ n, p::ps, d, e, i =>
      treeCheckChunks word n ps (p*d) e i ++
      treeCheckChunks word n ps d (p*e) (i + 2^ps.length)

theorem treeCheckChunks_all (word : ℕ → ℕ) (cuts : ℕ) (ps : List ℕ)
    (d e i : ℕ) :
    (treeCheckChunks word cuts ps d e i).all id = treeCheck word ps d e i := by
  induction cuts generalizing ps d e i with
  | zero => simp [treeCheckChunks]
  | succ cuts ih =>
      cases ps with
      | nil => simp [treeCheckChunks, treeCheck]
      | cons p ps => simp [treeCheckChunks, ih, treeCheck]

/-- This lightweight specification mentions `splits` only inside an opaque proof theorem.
The executable checker and output evaluator above never construct it. -/
lemma tree_exact {word : ℕ → ℕ} {fs : List ℕ} {d e i k m : ℕ}
    (hde : d*e*fs.prod = k)
    (hexact : ∀ a b c, a*b=k → pairTest a b c = true →
      (m ∈ pairValues a b c ↔ Both a b m))
    (hc : treeCheck word fs d e i = true) :
    m ∈ treeValues word fs d e i ↔
      ∃ q ∈ splits fs, Both (d*q.1) (e*q.2) m := by
  induction fs generalizing d e i with
  | nil =>
    have h := hexact d e (word i) (by simpa using hde) hc
    simpa [treeValues, splits] using h
  | cons p ps ih =>
    obtain ⟨hl,hr⟩ := treeCheck_cons.mp hc
    have hleft : (p*d)*e*ps.prod = k := by
      calc _ = d*e*(p*ps.prod) := by ac_rfl
           _ = k := hde
    have hright : d*(p*e)*ps.prod = k := by
      calc _ = d*e*(p*ps.prod) := by ac_rfl
           _ = k := hde
    rw [treeValues, List.mem_append, ih hleft hl, ih hright hr]
    simp only [splits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨⟨a,b⟩,hab,h⟩ | ⟨⟨a,b⟩,hab,h⟩)
      · refine ⟨(p*a,b),⟨(a,b),hab,Or.inl rfl⟩,?_⟩
        simpa only [Nat.mul_assoc, Nat.mul_left_comm] using h
      · refine ⟨(a,p*b),⟨(a,b),hab,Or.inr rfl⟩,?_⟩
        simpa only [Nat.mul_assoc, Nat.mul_left_comm] using h
    · rintro ⟨q,⟨⟨a,b⟩,hab,hq | hq⟩,h⟩
      · subst q
        exact Or.inl ⟨(a,b),hab,by simpa only [Nat.mul_assoc, Nat.mul_left_comm] using h⟩
      · subst q
        exact Or.inr ⟨(a,b),hab,by simpa only [Nat.mul_assoc, Nat.mul_left_comm] using h⟩

private lemma tree_both_swap {d e m : ℕ} (h : Both d e m) : Both e d m := by
  obtain ⟨s,t,hs,ht,hc,hm⟩ := h
  exact ⟨t,s,ht,hs,hc.symm,by simpa [Nat.mul_comm t s] using hm⟩

/-- Fixing one prime on the left covers every unordered factor pair. -/
lemma fixed_left_coverage {p m : ℕ} {ps : List ℕ}
    (hp : p.Prime) (hps : ∀ q ∈ ps, q.Prime) :
    (∃ q ∈ splits ps, Both (p*q.1) q.2 m) ↔
      ∃ d e, d*e = p*ps.prod ∧ Both d e m := by
  constructor
  · rintro ⟨⟨a,b⟩,hab,h⟩
    exact ⟨p*a,b,by rw [Nat.mul_assoc,(mem_splits hps a b).mp hab],h⟩
  · rintro ⟨d,e,hde,h⟩
    have hdvd : p ∣ d*e := by rw [hde]; exact dvd_mul_right p ps.prod
    rcases hp.dvd_mul.mp hdvd with hd | he
    · obtain ⟨a,rfl⟩ := hd
      refine ⟨(a,e),(mem_splits hps a e).mpr ?_,h⟩
      exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [Nat.mul_assoc] using hde)
    · obtain ⟨b,rfl⟩ := he
      refine ⟨(b,d),(mem_splits hps b d).mpr ?_,tree_both_swap h⟩
      exact Nat.eq_of_mul_eq_mul_left hp.pos (by
        simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hde)

/-- Exact pair outputs from a fixed-left traversal, using an externally supplied pair lemma. -/
theorem fixed_tree_exact {word : ℕ → ℕ} {p m i : ℕ} {ps : List ℕ}
    (hp : p.Prime) (hps : ∀ q ∈ ps, q.Prime)
    (hexact : ∀ a b c, a*b=p*ps.prod → pairTest a b c = true →
      (m ∈ pairValues a b c ↔ Both a b m))
    (hc : treeCheck word ps p 1 i = true) :
    m ∈ treeValues word ps p 1 i ↔ ∃ d e, d*e=p*ps.prod ∧ Both d e m := by
  rw [tree_exact (by simp) hexact hc]
  simpa using fixed_left_coverage hp hps

def treeOutputs (p : ℕ) (ps : List ℕ) (single : ℕ) (word : ℕ → ℕ) : List ℕ :=
  ((slotBits (p*ps.prod) (decide (single<52))).map (4*·)) ++
    treeValues word ps p 1 0

/-- A complete count certificate evaluated without constructing the factor-pair list. -/
theorem using_tree_certificate {p : ℕ} {ps : List ℕ} {n single : ℕ} {word : ℕ → ℕ}
    (hp : ∀ q ∈ p::ps, Nat.Prime q) (hn : (p::ps).Nodup)
    (he : ∀ q ∈ p::ps, q=3 ∨ q%4=1) (hk : 1<p*ps.prod)
    (hsg : oneTest (p*ps.prod) single = true)
    (hpr : treeCheck word ps p 1 0 = true)
    (hc : (treeOutputs p ps single word).dedup.length = n) :
    ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = n := by
  obtain ⟨ho,hsq,hpdiv⟩ := factor_list_hypotheses hp hn he
  have hclass {d : ℕ} (hd : d ∣ p*ps.prod) (s : ℕ) :=
    let h := slot_hypotheses_of_dvd hd ho hsq hpdiv
    slot_iff (s:=s) h.1 h.2.1 h.2.2
  have hpair (a b c : ℕ) (hab : a*b=p*ps.prod) (ht : pairTest a b c=true) (m : ℕ) :
      m ∈ pairValues a b c ↔ Both a b m :=
    pair_exact (hclass (hab ▸ dvd_mul_right _ _)) (hclass (hab ▸ dvd_mul_left _ _)) ht
  have hp0 : p.Prime := hp p (by simp)
  have htail : ∀ q ∈ ps, q.Prime := fun q hq => hp q (by simp [hq])
  have seteq : {m : ℕ | Shape (p*ps.prod) m} =
      ((treeOutputs p ps single word).toFinset : Set ℕ) := by
    ext m
    change Shape (p*ps.prod) m ↔ m ∈ (treeOutputs p ps single word).toFinset
    simp only [List.mem_toFinset, treeOutputs, List.mem_append, List.mem_map]
    rw [fixed_tree_exact hp0 htail (fun a b c hab ht => hpair a b c hab ht m) hpr]
    constructor
    · rintro (⟨s,hs,hm⟩ | ⟨d,e,s,t,hde,hs,ht,hcop,hm⟩)
      · exact Or.inl ⟨s,(single_exact (hclass (dvd_refl _) s) hsg).mpr hs,hm.symm⟩
      · exact Or.inr ⟨d,e,hde,⟨s,t,hs,ht,hcop,hm⟩⟩
    · rintro (⟨s,hs,hm⟩ | ⟨d,e,hde,s,t,hs,ht,hcop,hm⟩)
      · exact Or.inl ⟨s,(single_exact (hclass (dvd_refl _) s) hsg).mp hs,hm.symm⟩
      · exact Or.inr ⟨d,e,s,t,hde,hs,ht,hcop,hm⟩
  refine ⟨p*ps.prod,by omega,?_⟩
  rw [count_shape (k := p*ps.prod) ho hsq hk,seteq,Set.ncard_coe_finset,List.card_toFinset]
  exact hc

end UnitCounts

namespace UnitCounts

/-- Twelve bits per dictionary entry; code zero is reserved for word zero. -/
def packedWordDictionary : Nat := 0x5793ac3a73a63a53a336f31b31330a3072f12df2db2da2d72d62d52d324023f23b23a23923721d21520f20c20b20a2072062052032021e91e41e31df1db1da1d81d71d31d21cf16315b15515114f14e14d14c14a14814714514314113f13e13d13c13b13a1371361351331320c60c50c40c30c20c10c00bf0be0bd0bc0bb0ba0b90b80b70b60b50b40b30b20b10b00af0ae0ad0ac0ab0aa0a90a80a70a60a50a40a30a20a10a009f09e09d09c09b09a09806206106005f05e05d05c05b05a05905805705605505405305205105004f04e04d04c04b04a04904804704604504404304204104003f03e03d03c03b03a039038037036035034000

/-- Extract one byte by a direct binary shift. High, omitted bytes are zero. -/
def codeAtPacked (data i : Nat) : Nat := (data >>> (8 * i)) % 256

/-- Decode a certificate word without an Array.push chain. -/
def wordAtPacked (data i : Nat) : Nat :=
  (packedWordDictionary >>> (12 * codeAtPacked data i)) % 4096

/-- One byte-coded natural per witness, in the actual fixed-left tree DFS order. -/
def treePackedData : Nat → Nat
  | 0 => 0x3
  | 2 => 0x5e03
  | 3 => 0x5e
  | 4 => 0x5f
  | 5 => 0x31075f5f
  | 6 => 0x5f5f3108
  | 7 => 0x5f5f
  | 8 => 0x5f31316031653205
  | 9 => 0x5f683161
  | 10 => 0x5f31315f5f31317631053b3131063305
  | 11 => 0x83310404343131053132073131655f68
  | 12 => 0x5f31063104833104310b315f62315f05
  | 13 => 0x5f315f315f31605f
  | 14 => 0x830583310405310433316031313331083138313207316131313731135f316101
  | 15 => 0x5f0604315f04313131310533313112173131625f31310532053331313a5f315f
  | 16 => 0xa00407325f31315f31051031313432313431315f6031313231323331315f5f0a
  | 17 => 0x330607325f31315f315f103131343331323131046031313231326031315f5f5f
  | 18 => 0x3130063306311e3160310431310c31183104055f043122313a3106313104315f3031333131323165050631336131343108315f31315f31323133315f61310601
  | 19 => 0x31043104043104316031053131333101311131840c3160315f313f3131353106303177310740310105323132053132310831323131323132315f315f5f31016d
  | 20 => 0x330407043431315f0408043131373431310510310412043106313136073131045f31054541313104310a0531312e04313104603131343f31043131333331315f31303231060515310731313261313106053131381f313132055f0c3131343231081c8931315f32313431311461313132093131370631310c31323331315f0606
  | 21 => 0x5f04060507040731353131043107443131355f3133313133043a5f310431310531080d3130313161065f3f31333131320531313231612f313231315f316e355f
  | 22 => 0x3105311207310f31313f313761313c316031053131383136043104313133315f310431040531373131303101063183315f3110313183313305310a313135310c5f3130313132313206310531314031060505310c06310a31315f313430315f31083132313135312a5f3106313132313231323132053106313109316136310106
  | 23 => 0x315f04310631315f04043133313483313031058331330431063a05310431310a31301131043131830c31315f3101333138313137313f363131045d3101313101340531323179303107053e310731310105340931613131320531313331323b310831310605323f3131373b3133313132310c32316131315f3231310931123365
  | 24 => 0x310a31310633040507073033313131318404063431313131313131310b06856031310431045f34040538045f313131315f33330531313131313131313336045f3305055f3131313131313131053c3207053131317833333406326133313131310862320105313131313131313235373231313131386132010543340131313105
  | 25 => 0x5f053031060404370755313307310431319431345f31053133310d31310631043004043104083110050431090431013131333104063104313031353131363105315f05050d313331323107313105316605313231313331343132313332310131085f3101053161316531053131353132093133313161310f3105310133315f71
  | 26 => 0x3731330506333106075f3114073105318d310b31053f31053105313334318331315f054a33310f3110313431313831360404310483310531043133313133315f3431353104043104057631050431043133314a31310e310a31433106053133313133313506310c3160310531310531330530313a553101315f315d313135315f310531330d3132313e31063105323132063b050633313431153107313140315f053133313133311a313d31062f3134311f312e3131013134310531333c313b310806313205313331323132313135315f3133310f3231323138310531313231320931303131323132310131053231323106313031310131093139315f05313305
  | 27 => 0x30310424076004319b043137310433313104053133313136043e12310431310130313104053335316031310c31050431310104314331313331335f315f31310531a433315f31313206010531333131640531315f318332311f3131343132333108051c3132313115315f83313a31313209313132313309310631310a3105325f
  | 28 => 0x5f310631045f3104045f310408315f31310504330531333106315f313160315f330405313137311b310131010a310131313331050431343104314531311c3106310b31776231323107313231313231050531333131343132055b31325f313431081e31321c310b315f311d31310531320931053131363161313a31680c311401
  | 29 => 0x319b053104830131312d5f310504333104310539073131361031313b05313101310404313133103131063031315f34310c31313a1731313304313160373131043031313a36313138063131330731313207323231315f3e3131331031315f343108313132053131375f31316161313165315f61313101333131323231310a0861
  | 30 => 0x330461040606314230310b3105043104040804060a3110313109313304313431310505305f3134310412310c5f313331063105313138313607313a313133315f3c3135310405310660313031313a31830c0a313c343133310443316006310f313104310406310c31055f31375f313f31043104313183313305313d313135315f313431010d3132310605053230311b310731163131323132323132313140310a05311131312b31381f31343131323132053d3142063101313101313332313231081c313305310131315f3106323132315f310831313531163431373131323132093143313133313706313e3131013118310c316d0a313331313931015f310101
  | 31 => 0x833106310483310461310731041431040430310408313331040c3134063108313105042705313431050931333031333106313031313031330531013131103101400405313101313a33310631310531830c330401333145313123310693315f3131513105043105313133313f04313431043112313133313504310531310a315f310b31306231323131063105013132310731323131323140163132313132310105311331310631321131333131343132055f3132303133313107313201313431081e31321c310b313105313205312b31333139313134313208310d31315f3132093105313135316133313631313631013133316833311431313a31016d310667
  | 32 => 0x3105a031060431040731310f0704343131340831053131373e31313331013c316031314a31300531313407310b3131360431313431123031313304313431312c310449310431310605313104310c0431314a05313731310406313123313388313431313531046131315160315f3131330531313a31064b31315d353141313101303105053132303131213731053131320631311131343331310734310931310f05056131303131010631314231346c31315f32310531313432313133313b6231083131320505323131320531323131617731310631320b31313b2e3106313132312e0c3134313132053131063132613131093331363131616a31315f31330619
  | 33 => 0x3130060406311e3107310531070831423104043005318331373104313101310404315f310a043109043031140631043110315f3104403137310631330431333138040431310731333104040c0b3193310431053131043107043431830a31043106603106043134310a31013131333136316131340731303105310a3131073101313005010431223105312a3104093145313031333031053106313c31313731010c040431313431040504313c3a313531043106313135310631333124333104314031063131053106311131044531373105310431313631343104313735314231043d31350131043104310631313731333101313a043101315f3133313109310a30310e050d13050731053101053143310631533131063133313731320931303107323105073105314331323131073132313831110a31323106315f3131323107051d3132363114310631053131063138310531360531593134313231313431320531063131323106313731420931323113313431313f313431093133323133310805373105323130310b3133353132315731093131333101313a315f3231353131053132053117313c31493131613161313231613731063139313231311a3132093431613231063105313031313d3137315f31320c3133313d315331313631093031323131533132313231121c31063132313731313231013133310633313265
  | 34 => 0x33040631070405425f31043131073160040631010431053131403104083138313130040510310431040a31060431363106315f31313331360731333131043106833105310518310460313b31310431010c343130053104310435315f043144313104310b30310c310536313441313331043112313137313305315f31310a31043108311234313231063e3133323130310731343131013132613107313132316205311331316131381f31383131343132053231070c313331313f31340a3132310832313065313a313105310e1731323132311d31315f316161313f31310631320931053131063137063165313136315f31533132333162313132310e06313501
  | 35 => 0x830a04833131043106043337313131310405313104330637063131315f3d33040431073104065f0531313131425f5f04080504563131313130040533313131313104313137040533043131310405363f0533250431313131015f333631313131060e0104313131313914040131313131053131313338420531313131045f070631053131053365380e310531095f33323f30070731313131333208053131313107050608053131315f320533313131313131313132050c12313131315f34373205330a3231313131135f3207313131313131313105323a36313131313201330d053131310732343a313131313261680a3905013231313131344832333131315f
  | 36 => 0x310445040608313107043131073133050407043131310f37043104330683313130413131313105043131071d3304313106313305045f31310a33313131313b013106343304343131055f3131313104060c1731313131330405313401013331315f04313131316134313133375f3631310431043a33053131045d31313131055f533205313131623331315f3205083131073105620734313132053131313185060531613685323131063c313131313332056231313131323431316233323b3131080531310531320d3131055f323f313131315f08053231313c3b31313131343231310c323f373131053231313131610132063131313133053131321448333106
  | 37 => 0x300406330431063107040531040507423e05040831313131313131315f5f330404073131080434050433051231313131313131313340043708015f3431313131313104310525013310010434313131310431053112043d100437013331313131060183040531313131313131013304360704053e313131313131313104063b055306050431313131053131315f01040534044605043131313131313104373d010c3104310a0501040506043331313131043131312e3533610405106431313131310431310433051533040c5f3131313105313131423628345f33043f3131313104353330313131313131313105373a33053b5f3331313131313131313805040931310e0537073208770534323131313106313131053e09331532330831313131070632053131313131313131335f0a323209070f31313131313131310632055f050a1333313131310631313106053a381f05320631313131313131310f343332053131315f320605323305013131313131313131333f32340a5b3f32313131310805313133320b063234350531313131313131315f33326233380632313131313805373431313131313131313201330630113201313131313131313105083432093305323131313105313131093d323706323005313131313131313132365f01313131310c05353205363233313131313131313134323301323a010a31313161
  | 38 => 0x310604060633063107050431073105043104330105343131850431313131045f04833131313130050431300606043131105f31310431403731313033043431313304053131310433310446050b3431310405313131310501043134850a33313106310504043831310a3331313131333631310434333e3131053a313131315f0431051104042205310535313104310805313104333705313106303131313137040c043131313104300531013c0133313104063131313135083131330c050431313d060431313133043131040130723131050431313131043431310a37333f313104313d3535043131040631313131373331310f3a04333131303d313131310560320e31310d055f0631313308053231310638053131313e33313137323277313107313233070531313401313131310d323131055f0a073131063231313131325f053109323233313106053131313105383131323605403131013431313131343205323131313132053131374233833131325f313131313f34313125335b32313108323131053132303131303334053131323331313131331531310506063231313131333205343131385f31313131090131313205300631313337313131315f320931341c333231310543313131313d3731310632320531313b3e31313131365f5f0531313131053231313209363331313e3231313131320c313133013a623114
  | 39 => 0x300a06043433603006313131043131310707053131313131070730300461120504313131313131310a040433300533370414055534040433313131313131313131040431063131313005330405016006100404330d053304313131313131313106338314045f3d34043131313131313131313131313131310437360538040406300d05a0040601330431313131313131053131310431313104080633340433860c040431313131311b331f04333534050504043811333d043131313131313131313131313131313106603535043605343a330c34335838373131313131313131044612330c04333a31313131313131313131313131313131353533360583170431050e31053131310d1d0532090b7b33330b32050707053205313131313131310705330105065a61073131313131313131313131313131310501063c34323208055f13340c323236313131313131313106313131313131312f32323733343d32053131313131313106381533320533340c0105323c30063331313131313131310831313131313131050e34373233080130053332053a150c313131313131313132551d050a323201053131313131313131313131313131310132323530063732093205386264343231313131313131310531313131313131014064323a36335f31313131313131313233386533323205053c6243323334013131313131313165
  | 40 => 0x31300431310e0431073104050f31310631048331310405313431315f1d3131090431313304313161043a373104050f31103131040f31313731335f3131343331460405370531313331043331310493310431310504313111045f483131333a31063e0531050734310a313104333131363130043131050431053131333831310f3134113131056031053131330131310431330431310604310631313a343131120c043105303131090504573131333531043131160431311431053c313106053193310435333131053111043131060431053131330a31313431043431313f423104013331311206310431310104313133315335313133013133313135103131043031313a4931313031053031313205310631053005313133310f3331317730310733303131a433313831313264313132311e0531310632310631314033313105051d093131334a31063131053231313831050731310705314f31313277313132053131336431310a3101323131053231133131063d3131343132343131323331080531380d31311831333231318a32315f3131300631310531320531313235313105353131340531323131353231315f3109333131010131433131320531313209325a3131325f31053131330631313731330631310133313231315f32313101333131320131313231303a31313362313631315f513131063105323131013214
  | 41 => 0x31053331311205310731310f0f3131423134083131330731613131051d31315f0405043304313105040704310438043110313104333131373104053131043c31333131370531313331130731314e01310431043404313183040504313130043106045f31050433310a313104013131363106303131013031053131333431310531045c3131040b31050431333a31310431300531313483310631313a333131880c31313a303131060505333131170531043131050431310c313504313133043134313135103131303133303131343331053131330a3131343160353131360a31040e043131400431043131010431313331043331310405318331313541313104303105054231313031215f3131330131063131110531313331073231310632310708053131320931303131323331313231335f31310533310631314061313101050532313134053106313130323131383132063131323731423131325f313132053131333031310531306231313461311331315f33313134313c0531313b0131083106380d31313031060531312a5031303131060631316f3133483131053331313432313133323132313135323131613132693131320a313331313205313132092e0c3131101c31053131330631313731093231313732313231315f323131015c31313234313132313233313132053101313105363131013111363131330668
  | 42 => 0x310531040604043107313031070431423138312205314c3148310531313031040405a03131303161040731300631343110310431043331373104313304313c314531063131340533311331300b318531043130313112310c043331830a3107310604044a043105310a31043131343136310631340731043105315031310431073104040604310a3105040431040c314531a005333a31043106313431313331830c311331313f31040505313c3531373104310531311e310131383108333106314e31353131043130315f31045531333105312031313531343134313730311a31040e31353431623104310931315f31333133313a04314b31303135313136315f303105050d49310a313231610531073106313431313231333107313209313231070805050731303141313731313331323110310e0a31333132313431313c3161050531324c31323106313431313231383134313605313731433133313137313205315f31313e3109313031420931063113313231313331343132313332310131083115310505310631063133203109313b313231313731013132316832313331313031320531323168313331313231063101310f3031013101315f31313531320932315f32310d310531323131613137313831320c3132316a310631313231015f314c31313731323133311e4131013132313331312b31613143310133310918
  | 43 => 0x3134053104330131310a0431310484310731313004313104593131330731310504310504073131333431310611313137043407313107013131333031310533316004311634313106060531050431310431041331310504313138013131183a31063004313104013104053331313005310a313133333131050431313b5f313101316004310604103104330631310533310531040683313133043131040631310d0c0431381731316513313133043131040504053131333431310a0631318301313031313304313135433131140b3131343111833131210631313433313104053104330e313105333131043831314b04310431313e3d3131363331310505313109343131063231313205310509063131333105333105060531075f32313132093107300831060a34310532053131333231323131320531313c6131310837313169053205313133323131070f3131375931063131470131313761313133323131320531311462313133323131320a313134313c32313132423131336a313105333108053105053131371531313208313164310b063131320b3131080531313335313105333131303231313e0131310c8531483131015f313135053131343231313209412e3131013b3131333231313233310531316132313132343131066131311232313132063131013531313333313105314805313133463131321e31315f3262
  | 44 => 0x330a0405340504310707043031310442830431310b0431313131305f31313061043108050431060e043a31310407313131310904313133370833313139343131310405090531303310043131150431310431123404310c170411313104333131060e0531053831313131340431310a3607063131013e3131313104333131045f4e0d3131830c3131053130333131010438050431304131313131043a313133010c040a0631315f30050431310d333131043147303131340104083131045f31313131043531310430301e313105613131053140333131373430043131363f3131040131310430313131313383313134330553313135333131313135353131600431055b3a31314230380b313106323131063105140531773332303131320631310705313116013131313108323131333230513131050131313131324031313208055f31311105313106310630313165381f5f31312e4031313131423231313d32053132333131325f0c0131313024313131314668313133340a32313137323131083132383131053030053131100a31313131451131310662173231313332313132303131323431313131353531310d5f393031313761313131313332313137320932313130323131053137333131363706333131326131313131345f3131330631310c3231314332052c3131013331313131320a3131321e390c313161013111
  | 45 => 0x310a30040604043331050e0407310420065f31311e333131093431310507313131040430043130600b31040504313383050631318304313101053131333a313104080c31342e313104053131330831310a040436043134383131043331318336106005315f0531310f3331311e5f313104315f3031310833313138063131050f31318433053101043131053031314b0404333131340f31310445313153373131310561043131042d3131330431310437300b313105343131333531315c4231310c040431040d31313304313104053131313135353131330131310137313134330405313133613131040931315f333131313104333131353531310410313118013e0531310e3e0531341031315f3331310d311333053107073131050131311838060a31315b32313105343131853231313131065f313105323131333431313d32070532343131053d31313237313107050707313105323131061231315f32313131311e05313133190531060e313101330a32313132343131013231313233313108340531300531310d3331310830313105313234313137333131323d31313637420c3131093331310608313105533131313105353131341631313a36313133013131053231313201313139323131320105063131173a3131360531313373313131313206313161393131323331313465335f3131063231310133313101323167
  | 46 => 0x4d5e0303074c030303030f080303050603030534030325080c32033134323131050c0303323803310303340a03310e330303013203315e3207080331050131310303110703033e33090503313201313106300331052003310303093203310732030332080303325e300603311c0931310132033107323131033133403131820903034a3203033432300603311505033132050303320703310303340903313a380303050103030636325e033132403131010103310c3431310331063231313332303203030c3203310303423303315e5e0303323d033132420506313137823131173d0331056231310331325e3131323403313061313106333d3231313f323131300d03030532030303030c090303631203033261030332330605033135013131080b03030a050331030305300331320f03030a61033110061c3231315e32313103030532030340326101033137343131320f0331325e313103315e35313133010303063303315e14323031313206313105343131093731313131383231313432030306360303055e0532033109323131093403311143313103313233313132370303303203310c3234333131305e313132063131323e31313131376331310601300503315e3031310331363231313532033106263131360d3217313132333131143231313432313131314006313133253131323931313201341f3131010f3103
  | 47 => 0x580504303031045f060406310904343107330431312f043107040505053131063e3131040b310504050504313134043131093431315f3331333131013731310904050831040106310a313104333131040431316504313110310705313105343110040931310405310431313f04313137083131376131313331331e3131343c313153050405053731343104370f313133103131043331310431060431313404310433123104070c315a313104053131040431310704313122315f333131330731060405050531314a043e0731313833313104333131333a3104313138043131360731310601313134310405313104303131050431313a04313c313133333131073304114d5f043101040805310405063105043031310401310431313304313145303104443831313331040a313104833106010431310f04310531313a163131850c060a31313449311b31310505313109053131040d313104313433313133373104083a3131013331063131043431310404313143043131053105253131061031315f043131330431063131350c3131053e3131050531310d3104303131043331050530313137093137313133333131343331310411313137315f3531313f0431043131330431313531615f3131300531043c0531310511310631310434313133053131305f31313a3153333131334b3131335f31313d3531043131350431311b315f3231310732310d31313a0a313108303131070631310505050a3131320731060f0531050534313031310a1b313133153131320731313231073231310832310731310a163131330733093131100631311e0831313005310531313215313132303131050531310831511c3131063331313233313132343132313140323131050505313211313132311932313133323106330631312234312f313105053131381f31310932313105050507313140373131063731313433313331313249313132050530313132013106313133323131610c31313d503131423101053131050d31313d32313101323105313106123131343431315f093131333132303131320c3108321c3131320531053131383231311065313106103131333133353131010c3131133231313332310131310e0131310535313105053131653132063131323331303131320831313205053231313432313161343131193331333131350a313125323131333231311d31092731310a0531313405313137063137313132353131320931313636313168313205313132093105053231310b32313f313133333131370631313234313132313332313101323131360c31313e05310531312b3c31311731330c31311a4c310a31313205313132053131013231315f313033313133013131323531313233313231310e323131060631313934313105310536313101125f
  | 48 => 0x5f04063033040705063131310931053107040531310431310733560405300804300504080b060430050431313131313131310431313131313b04050c5f04331404073131043131310a07043310080461040a051204053330313131313131313110053131313131310401080604403037083934046106073331313131313131313131043105310431330420050f04013310010433150604073131313131313131043105310431313130330434050104870401011404343005313131313131313106335f04052701040431313131313131313131313131313104053338043339360704052836043334313131313131313131313131313131310109303306013b0430060504300506040431313104313131053131313131313104120633040b05453304010544043433313131313131313106313131313131310508343a33373d040c310431313131311b041f3a0504300d0506046033010405313131313131313104313131313131310609040e0f353306040533430433340f31313131313131313104063131313131060533040c33370460040c4a050434123131313131313131053131313131313134044e33420405343054040611053337313131313131313104601233043d053531313131313131310431313131313131333504053d373a33050183043323463a31313131313131313131313131313131343301353801626031310e05313131310d15053a0a05323032053334063301010531313131313131060731310531313132070c0532060a3315300132073705323131313131313131070638051632063307313131313131313131313131313131056c0632330844328f33073b0507321031313131313131313131313131313131143233403032011c050a130711613432313131313131313106310531313131313233343005063a381f0533062e325f36053131313131313131313131313131313c5f05325f343332053131313131313106321533013205060c07053d01053242313131313131313131313131313131310530321d333f3234325d300532300133313131313131313108053131313131310506303833320605330132051030323331313131313131313131313131313131350532090133326832330601053a010131313131313131313005333208330d3205313131313131313131313131313131320605353205330c37325f3335320568313131313131313131313131313131313334383201013432092605363205330131313131313131310531313131313131543432335b3d32370637303201090b3231313131313131313131313131313131323537063236090531313131313131310a333632055335320532860133323605313131313131313131313131313131314d3205013432330106053239613332063131313131313105
  | 49 => 0x3134060b04040631310507060404013106311e3106330404093105313106310431080404303133310b0704040531123105315f310404315f0131013131043107040430310805316004045531311831300a0f040430310531313331040a31383110315031313931040f31333131123133040431335f3134313104313433310a31373104040530313305310431310531303105310a04313431311e3134043105310404053131163105043106313134310c313031040531533131373133063130310630310105310431050631335331043104310f313136313804318331313331360733311c043107313130313a04313331073133313130313305313b31310531043133050811310431310b310584310431040433310530313304313031310531453105311904310e3131443109043105318a3105313117313a01313731313731040c3104313130310530310431310c313c31013134043161313109313304311831043106313134314304313b313133310631333104063135313106310456313331333106310404310a103105313104310506613105063133313106310c05313431053104313105315f0a3104313158313731093101043105313133313f043136310404313c3031053104043109063151313631043131353101143133313137313305353133373104313105313d333104310431343131333135043105313101310532050e313108313432313031313331080d33053244310631314d31320b31333106313331050a313205313431310531323105310833313c313132317734310531070531303231073131093130323105310731053131013132063142313101313231833132053130310501313209313e310a31073131323140333161313132315f05303133093132313105313033313231323114313133310632310531310a31383106310507313331310b313405313c3105310131310531326131063131343132053106313105313d30313231313731423107319c32310531313331013231343132313031315d310e32313331313031333101313201313c313105313233313b31080632053106315f0d3132310530313305373133323130313105310932310631323109313133315f06310531313a3105310b3132353133313138313205313f31313531050e3132313138315f053132310531173131053135323148313161316531693134323105313133313732313b3101310631313431323031333131013132090c053456313531313231053a313331353132313134313305313231313d313706053136333132313106313e303132313231053131353105323101313136310134310531313231053531063131323161313f31300531323131363133063132310131323131303139333132313133312c3133310632310c31313a310532313361
  | 50 => 0x330a30306105050d063104310931043107073131313131310707043005060442340409300b040806053131313131313131040531313131313b0901063008150104083104040505310a0448051004840104142f04040706043131313131313131103104313131313104303404043333370805043737550433313131313131313131040631050431313a0505370f34073310040d0515043d06313131313131313104313131043131315f04193405040b0104340704043333043131313131313131060e045f055f040904313131313131313131313131313131040934380434013607061501010c3d3431313131313131313131313131313131305d043336010407370d0406380c040f0431313104313131053104313131313104080133046506043005054434a1303331313131313131310631313131313131050a043a3d3333060c043131313131311b34013a053f010d050411060d33333c31313131313131310431313131313131060447300f0434610408220404383d0431313131313131313131313131313131063004350c300430941e0a4a05614b013131313131313131053131313131313130064033353537343004341211343837313131313131313104010c3304303535313131313131313104313131313131310633338330043433053804305f33333a31313131313131313131313131313131040635353336200431050531313131310d1d090b0a490609300b070706322e0105313131313131310631313105313131340505301b327d331530063207060832313131313131313107050506164a323307313131313131313131313131313131053a3032323333323a013d0a05015a663131313131313131313131313131313134483240303c3206055f0c3211050532313131313131313106313131313131313432010b05320f381f3032012e343236053131313131313131313131313131313234423232373d320531313131313131060f3233013e320a0c38393d34240a423131313131313131313131313131313105060707123333340a3233090932013331313131313131310831313131313131050e32063533050c4005055f100a193331313131313131313131313131313131375f0a0834372d0f1732240105320608313131313131313132300a320810143205313131313131313131313131313131013235350a322b1f303432330961325f313131313131313131313131313131313233333232353732090a62363032560131313131313131310531313131313131384c37333401363706050532323834323131313131313131313131313131313133323401653233013131313131313131320e1532323743320534326130333201313131313131313131313131313131315f10325f38063201060c1439614334013131313131313106
  | 51 => 0x3105060704310631311207330431343107310505043331040f31013104273104313304063d0401310b0104340531123134310431310431011d31043131043105040545040809313304313331313031010407050433310631043331040f313431100434313101313f0f311e313105313731043133383104313104313430313c31303104310504310b05050431310431331013040601310531310131053331093104310531313331340431063131013107040531043a31333131373133073183310604313e0531043105043138343133310a31343131363138363105313133313607063105043107313133313e0431303105310a31312431333f3133313107310431040505113104313104315f3031043105042a31310d31334031333131123145315f313304310e313137310604310531063144313130313a34314f31313731040c0604313104313a333104313104313005053134013133313117313330313731043106313130313004313431313531050433310408310c3131233104053108315f310631040131041031053131333104315f313004313031050531060431333105310431310431330a3133313104313431513105333135313133313f163101310434310460310531043531043331123104310631313531010431343131373133050431530f3133313104313350314b315f31053131333135333155313101310c32310e31313e310932073031317031053133313230310831064d313205316631063130310505313005314131313e3133310731103731323131323105333132310708313332310731315f31083231053133314a31310131327a310931310531323110310c05315f310505310609313331063132313132314034313231313231070505315f093132313132313352313231063105313133313033310731310131383133316107315f31310a314005313731013133313106313230314931313431320505063131323133643132313132310c315f310533310131313331060131013132313a313107310632313031313f3134315f313234313031315b31320a31053108313231313231380d3132310532312a310631337e3135313134318c4f3105313231093131343105063105313133310131423132053106313105313230313331313231060e31323131323134053132313431333131013135353130313109310531013126323105313111310532312f3139313731313431320531353131613132092e050533311c31313331325f31013105313f313134313332313331313d313706323133063132313132311534313231333134313135310101313c31313631015531053131333132333106313153313231053130323133313136313332315f31353132313132310138313231313231053133310138313631313a310134316164
  | 52 => 0x313d0430310e04010631083109311231073104310f05043107083104050a3104310405300b043130053104310131043130040b311d3107313101310131333101040c0731043160310a04310531043108045f3107040531120631373105316131100505310f315f310430313f312d313731063104313031330431013104313331600430310504303131070437310c313310043105310431300b3104312a31043104310631043105313104313431043107045f3101310f31010a31483123313a31066031040507310404315d31043134310a3120310131093131333138313931360730315f313331340731393133311431053104315531043131073133313b310431490604310505040431133104310d31053135314031603104093133313031453161040b31063133303130310131333106310431473104313134313a313d31040c041731303105313155313a313031300504315f3104313c3e3104313431353104310131043101313104312631333117313331433134311f33313c313e310831363104311031043106053104313731043111314a3134310138310a315f313731053109310a313431314e3133310131343104310b3133313735313431333142310401313304363135013133311431303104313031043130313104311f313a3133050131043146313a0431353104310a315f31013135313331310931353101310632313831323125310d13313a31053107310505060630315f05310831013109310631073105310f313106310a315f3133310f3132315f313232313331323130310738060a313e31330731013106313331303105313731323105073132314431323132313b053231010a3132313f313231063108313b3101313133314031013107051d31323106313232310c3132314a3106313e310a31053131063130313a3138310505123107313605310631373159313731323136313231315f3132313331320531433188310d3131423133312331013132313d313231420931323133313231323105313231343131323161313231343109311a315f31333f31343101313331080505310d31373105303138310e310c3132310131323133353132310131323132314631063120313105313031323101310a316231213101063138310131353131050532310831320531353132315f313a31383135314931316131353133312e3109313331013101563133310131093142313231333132313138313231343132093531363105311c4831093105316131053140313231193131323133313231370630313231013132323130313231333159313331303153313137311c3101315f373132313d313231313631323135313231853101313631011c313a31303101313531303116313731314031143133310131323139313231013331323101313201
  | 53 => 0x310a303031050501063d313109163131070731310f09313107312d3005312042310408040b0407040506313101053131300405311d0431313131015f3131092d04080431040504310a040f043131830404310401043104300604313105043131108e31310f0631310431043f313133373131053731311433043431310486313130043104050431313105053731311e331004070431313d040b0631312a4e313104360431040b3131313156043131010404310461313133830a04313136043131063130010531064a04053131041831310a3931314b34313131310438313104360731300131313d340707313133153131050131313733313131313033313124293131300e31310b120435043104013131055f31310105313104310433313104453105050831313033300b31314c343131061c3131401231313131303a313133830c043131350431313131013a313109300531090431313304015f31313408313104053131040931313131470431313404043104433131040c333531313033313137093131100d313106313535313134303131604a05310b5f3633313159343131050431310a33313131310933313137343131340431313837570b31313336313104310433043104350104313114043131045f3131045131313131330431313433053130303131333a0455313104013131361631313e5d313131313535313104065f0505315f1031310d315b3a3131423031313d0606310101055f313101333131060a31310532313131310530313101333131083231314732093c3131070731310705054e3131323307073131063231313208313132013131053130323131333231313d3b05315a01323331313234313106303131303e313131313240313132190531363231310532613031310d343131063231310a32313131317f17313112383131062a31313236053231313032313132053131323c31313131423231313d32056131314705313131313233313132013131393d31316142323031313234313113013131015f313131314601313133343131330131310133153c3131523b3131083006310d223131053132383131051431050511313101333230313132013131300c31310635313131310b303131010131312e083131011706333131013f313131314b323131643205063131373331313705313112323131313135353131010131313233313132014d3231313032313132383131323b3131313133323131373209310c3631311c0130613131051a31310535313106333131313137333131363706310532313134320c0931313d3731315a323131303231313131341431313301323d313132303131313112323131433231313218313132011c323131353231310133313148303131313132683131320c31315f393131345f320131313233315f
  | 54 => 0x5a05310c33310505060433310904063107864431312f14310704310405313104403108070b313110050516313133053131090531314833315f3131083031310104050431043304310a31313310313160043104140431312a31070a313105343110041231310408310431313f04313137083131043e3131333134043131013c313130363105053731333105050f313133103131331531310a31060731314e013104360431040704313d313134053131830431312d043131053153333131308331060431040531310404330431310933313104333131040731043131380431313607313101013131343104303131043031310559313133053101313133343131045f04310435043104040804310405043105043031310405310431313304313145333105055f31313331040e3131040a3106013831310f34310531313a333131040c06083131350a311b31313a053131300531311e33313105312233313101373104330431314a33310631310f37313109043131430431311831351d3131330531315f333131370931063131040c3131043031310d0531311031330531313433310505303131330531443131333b3131343a31310111313137315f353131365f3104313133043131353147603131405f3104610431310504313331310501313133053131043331313a3155333131014b313104223131043531043131354131310631330505310732310d31313a0a31310d32313106063131180505213131330531060f3a310505063132313105323131331531313207313132310732313108323107310505163131330732013131320e31311e24313101373105313132333131323031313b05313109313305313134333131303331313e3431143131406131310105053132113131323119323131343231063236313132063132313130053131381f31315f2e313136050501313132053131330531313c3331423131325f3131320505073131330531063131330131315f0c31313d3d31314231300d3131340131310132313101323105313101333131343231310532313133313c3031313b613108300631310b30310505313833313105333105051031313331083531310150313113323131353231013131103e313123323131250531315f31330531313f3331303131320831313205053231313332313132053131323331323131353231315f3531313309313108313201313132013131385f31313b1131333131324031313209313136323131013161013131055f31050532313133323101313133353131370631313201313132313032313137323131320931313245313231311932313105310d3731311a4c310a313132053131320531316433313105313233313132013131330531311233313031310a3631316134313139613131683105363131330505
  | 55 => 0x330a310405060b5f040524303004043106310910041231310604043131311204300404313131050431310633041331310531180405013131040531313131040104080c08050404310805313131310e090a0404313131340431310134040131311031050104343131090431313131073304523131313104343131013c0133313131040405303431310509313104313d30340531313131013404313601100431310431143c01043131123e3131313133854c0431313131383331315b83333a3131060e3131043107330531043a055f313104310637573331310707313131318536070631313131013a313133500604313131310933043831313304313131310604400d3131043135351104040f8360313104310d05080431310534313131310c45350531313131340b04310c343004313131311c4f043431310a043131313133040c040401063d31310a0631313131333c1b0931313131063331313d373335313104310f09083331312e30313131313d0106043131313160043131330a04863131313101045f063131041031313131045f064831310431330631310433533731310504043e050931313033313131313837460631313131363f3131300106423131043431313131041331313004343031313131043438433131305f313131313433053b31313131013d313135356133313131313b550104313134523131313115013105300630050631623031313131065f0d32313131310f323131050132063131063101050f08313105323131313108323205313131313277313106320a3031310705313131310825313134370a3231310731121e3213313109323131313133323a323131313134320531093432613131313101322333313132373131313132090544313105313430090532342833313131316156193231312b0d3131313107381f5f05313131053431310b330932313105313449050131310732313131313d3205310a13050631313005313131315f42060f31313131300631314201013231313131054a363231313968313131311133053231313131373231314901323331310831050b301105311c0d313131313033050e313105313e01313134500132313131313048133231315f34313131310108013231313131333231313833323531313739053131310508313132330849313105313009053231312033313131310a123b01313131313a37313111060132313131313335323a31312732313131313732090a313131313243313105320110313131313233353531310544313131313637060531313131403e313132453b5331313131063c30323131375f31313131335f313134320d303131320131313131325f0a343131313101333131321833013131313132340c333131303b3131313134015f10313131310101313133010e32315f
  | 56 => 0x310a04310405303031050431040a5f1d063b080406043131091612043131313107070406043105310f09040104313131073131310504015f0531313134330707040807070805043104054215313131310a04313130093404313131310a2733370431313130340437043131310f30043306043033313131310504393431313131600436050531313105043d5f3131313131050431045f563431313131043d5f2810043131520b300431313131933033040b060401313131312a300433313131310631313105040a600531313148333d3404054d30313131310418063e313131310a402004313131313406093a31313131313131310c0d043331313131333b041c310d0604110405123131053160043033044513050531313104460d4131313131055f3004313131314105340431313131043131310834043a31313131013d331d0c04170c3131313130040519313131313131313104354730313131310433340605313131373306043131313130343d04013a04013131313106080401313131315f09043504313131100d043731313131063131310604403331313131330437343131313104093406053131310433383730330a04313131313435363f3131313104313131510a0430043131310646333a0104050631313131140435333131313104340133313131310436833d313131313131313106643535313131310110150430053d0c3131313138322506313131310d31313132340507313131313224013331310531383014320631313105070f32053a3206313131310133327831313131070506315f32063b31313131373207070707010931313131061233013131313130080532313131313c30343231313131053131310d333240313131313b16320105310a3109053206313131313a09323685320c24313131310d323040313131310601366b313131310a0c05343131313131313131050a4232313131310b333d320534323d3131313164053201313131313131313106324661313131313032333431313131322f330631313131325f0133093d073231313131333f3732313131310862050a313131310d2232330531313105313131303206303131313101320d613105313132062b013131313132615f61203b0132313131310101333231313131313105310e1a3233313131310501320105320a30313131312c32371231313131320535343131313132153a37313131313131313109383332313131315f343732093131315f010532313131313d0a34323534323331313131051a32093131313105320136313131310632403e3131313131313131323734063131313132013309384e0632313131313534333231313131313131313340325f313131310633320a313131313532103931313131393234063234390131313131320a01013131310f
  | 57 => 0x31040405064d310e060508311e310431070404310531013107343130310431423109050604113104050404315f31013130310b3104310531310431083133310504060704303134310a0531300434310404013104053331050631383104313331103105314431043104333104311c3137315f31063104313304313d31053138313d318d3104050a31310404303130313310053106040731040b3104313a313e310431063105313a313106315f31053104043331043130310c0a31333104313631060931013104310604313e31333105310a3133314231043131303133313931360704311a313331340731443101313331053104310a31303131053161313b315f31120630050404050431133122313331053149312a310431040531043130314531040430313431338a31603105310431063104313531433131333137310431140c3117310431083131043134310531300533310531063104393133310f3134310431013106310531310a313531333104040131333134310805310131043144315b040431063130310630313331043106310431303105310130310a31333104310531093104313e3131043136312131343117315831333137443104313731333104053104313631353331053104312e310431013106313331313d3137313a3133053331053104313a0431333130310631303130313431043131383104310531015f0832310e3105310d09311305323105310605333102310105310831773132310631073132313331313231063165313331053137311e31323331323183310631076106323106313307310131053134313231053101313031053331053144313231073138313231013231613133310531063133313a31323131303132310a3101053331053109313230053231143107310631013105313c31313231063105313831770532310c3136053106313231383132312f3133310531315f313431333132053130310631323131053132310731063101313731323142323107315f3133313331053134313b313133313f31323134313231073161313338310631053132310831053147310631053331323106310e3130311c313231333231013105313a313a05323109313431315f3133313231253132313a310531650631263133313231310c053331403132053132311731303130315131323105313132311d31333105310531323165315f3331053132313f31323137310131333131613119313431320932313405333105573109310631323105313231613134313105313d313231370661310a310131320c31323105315f313331053132310b3131323136311631013231063105313031310631533135313231333132313631643f313331323101310131343133313231313431323133310531013133313231063231503134313562
  | 58 => 0x56310404300504040630063109060131073304313114043107310530053131055f0831010b310530051604313105043131053331311c48315f3131043031310404040805040406310a313133103131090404310904313130310a053131063831101209313108053104313105043131370831313733313133313334313134013131530531055f34315f05040433313133103131331531313031070431313404310404123104040c3130313134053131050431310504313183310153313133073106310521053131050404333131040f3131303931313334310431313804313136073131043931313431300531313e5f3131010431313a3331333131333b3131613031112a5f3131200404053104040631053c5f31310533310431313304313145350504043331313331330a31310a343106010431310604310531313a373131830c080a31310a35311b31310405313104053131050d31313c31340431313304310404333131044a3106313130353131060431314304313101311d353131053331312f043131330431063131350c31310684313104053131043105333131013431053583313105333133313133433131343031310638313137310f0431313f36310431313304313135316047313130053104040531310451310631312333313133053131053431313a3104553131335f3131335f31313d5d31343131350431310531053331314c3e310d31313a0a3131305f3131340631312505320a3131323331063e0531050632313b31313033313133153131320731313231063c31317705310705310d1631313307333231310e323131240831313005310531313215313132323131070531310531053331315f34313132063131323e31383131406131310a0531310511313132310a2b313133343106330631310632312f313130053131381f3131062e31313605013231310532313105333131343c31223131325f31313205075f313105333106313133413131060c31313d32313142310d053131013431313d01313129053105313105323131340a3131063331313331323c3131323b3108061c3131320531053131050131313032053161323131333133303131830c313134303131330631323131303231316117313108053131053132333131323f31303131320831313205013431313433313105323131093231573131350a313101333131330931310f31303231310132313134053131373b3101313132333131320931310a353131613132053131320931053435313105333132313133323131370631313233313132313330313109373131363231313e3231053131056531310931330c31313030310a31313205313132053131053031315f310a32313133323131323331313230315f31310134313101323131393231310631015f3131053301
  | 59 => 0x300a0430040531313093480405043131063108040604340c040531310b34040607070431043405063131313130042830070709040531313104410507313131313004050b313131310933045f043131310531043104053833313131310504333731043131333037040531313104050b333433043831313131330639343131313131043105050933040631043104883405830504330431313105013304313131311004014d313131310d050433313131313131313104063c3431313131073905360431063112300407313131310a333d345f041605313131313701043e313131310411330b313131310704063a31313131313131316133360431313131333b8301340d0604110405310406373431313131043131310530043f3131313164131004053131313004013304313131055f333c040812373131313101045c333131313160050433043131310537330431313131313131310a04050a313131310633341706313131040b34383131313130340506053933043131313104010905313131313131043104335f303131313133043535063005043131313104336006313131313c340405043131310a38050431313131313131313304300931313131063a34330531313136051233313131310446333a330604343131313101053533313131315f044360313131313336043d3131313131313131343e3336313131315f041a05310531313332070705310631340532330d33150131313131093277a2313131313d0b0532313131310707183031313131053131310a053233313131310544333206310731051433083131313137325a05300507323131313105013312313131311530323b313131310605343231313131313131314d32303c313131313b12320105340a06093131310c30303205313131313131312b32093e313131313368320106313131064f05093131313136325f422f3041323131313132370501313131311f3205303131313101333266313131310531313132050633313131310532333431313131330630323131313132055f332233323031313131333f373231313131083105311c0d32053131313123400532053206013131313130063234313131313205013331313131053233653131313131313131300105323131313132330601313131315f323018313131313301320132340506313131310a32370a31313131173c013231313131323005373131313131313131332a32353131313101343732090a263231313131326406303131313131313131051e323731313131353543320531313109323033313131310536326132343535313131314532013331313131060532333131313105343332313131313131313101323861313131315533320131313131325f1343313131313932340905303332313131313201610531313168
  | 60 => 0x3004310505070b314004310a310609310605093104053108090733310431310630090434310405310b310433310401310504183105313104310414313431310404060c050531040504335f314531310d0a0504063104343110313134310433311042053104313137311d11310431313304313105315f04310431313c31333831313e04313304313305140431053131053404313c313301310f31318531050631040a333101313121043e053107313111333131333104373105313105313a363106313104040f073105313104315f0c310433063161313138310534310931313607313112313433310131310731260531318e0931333131333101013104313105371231040411333130310504045f053104060d310831313304341d31053131054a043106313334313031313431054331310133310431313a31090531043131010c48043106313101310604313431313c1b31313331570631053131373135343104330f310831314304050a310131310a0631310e310433313431311531044431310435315f313104310433313031310406313104310105313331313331370a310510043105313105313304313531313730313135313444310131315f314233310405310a310504310431315f31303331318504313a31318531093531333131330531310431063631383131353133543131053b31013131353152333139313101310842313231313431050131073131610d313107310132310a31311631063231063238310f313132053208310531313230313132313301311b313132310509310731310c31320831163131073132303107063331343131323132053110313132323131333139323105313134310132313133323123313140310532310631310105313105050b34311131313431333c313105613132313130310d3331323131381f310537313205313331313331323d310532343105313132313207315f313132053d0a310531310531331831013131420631316131323c3134313161313233313130053132313109312d34313231313305313105313432313231310a31333231083005319f310506310d16313331313305313105053230314131315031323a3131055f3132313101313433313231315f3231310631383231323131333135323135310534313805310831313331493031050164310531313531338a31323131013b31315f313206310931310631323331313205310931313231323d313331313209313132314033316431313231300531312c613133313133310c12310531313706313140313335313431314531050131313e3331323131613162343132313101310132310d313101315f32313731310133313133313a013105313105315f0131313337310c31313931050631483131015f313136313233310131311b31323509
  | 61 => 0x3331310506310b01045f043106044631340a0530073131340414043131330631070683310508293104310401073131040f0f143131300531043131060b313104045f040531044f310831050c3031313f040c043131043a310631314008313137043104010531313331010931313433310431310720313134313301313187063131055f3104270431050431040131313405093431043004316131310436313101103107060431310131041131315334311531313704313133310430313107333106043104303131060534213131830431053131330131313e311033313101043131043031313306313431311d3331313331043431313b01310a313101043131015f0431040531310511012a31041b0431300431040631314131052031313404310504403131010a31303131300431313a3104053131370d3153313137043131830c380831043904310a3131040131313031230a31313533313531313583313101053131330431310131043331313545310d31315f043131013104953131335f3131622f31060501310431315a0531313331830931050a0631043131363a3131346031311d0c31315f0406043131043031053131330931313f311b3331313634310431043012313104311c0131310630310431313b0531313331343531315f3331040504313134013105313133353131353151043131044531343131093831310f310b05310e3b0931863131013231310a31065f31310501310131313e053131334d3131323031312a310565313106323106313132483131060534253131303231073105073231310931320d3131335f31163131300631310e31320831313438313130243131383231083131320a31314031058331311132310531313234313101050631051331310f090605313132303111310506303131403151323131323431060b3831053001310631311e1f313132315f0631310b33313231313436313132055f073131320a31303131300631310f31070531313206313431313f013131340c3131680531313231061031313c33313231315b4031313231330c31313b3431081e0631313205311c0531340b31311f3105323131323b31053131332b313128323105091631313231353431313353313231313801313132315b3b31313f0d31423131061d3131303105323131323431083131300d31310a313a323131323531310c053131013931323131345a313132313009313133083132313108333131320931313205313133315d0a313130323135313132343131093133303131373231053236313135303109313135323131143132333131013631063131363231310631094c31316832310c313132143131233158303131343231803131324831310d053131333231311131323331310101313031313a3231310131325f3131332861
  | 62 => 0x31040405043130313104040904313031060508310656310809311231310f3142310905065f311b310b0c310b0531063105040431043031043c31043131333104040607040804040704313031310431300a05313a39313431314131060a31333110310531313431370f314431313031330410313337310431310131340e31383130313031050c310505316131319331303104045f04315f313104313404313e31043106313104316104310531310431013106315f0531073131303133063136310609310105310a31052a313342311131043150313133313804310631313931360704311a043133313104313a04310731073130313107313333313431313b310a3112063c11310531315f053584313831043113310504313304310d31310431453104045f0431343131043106043143313f3130313134313a34313331313d31010c3117313109310e373105313106313c3104313404313031310431330431343104310131313331430431013131343109313a310106313331310131604531443138040431043731041031043131343104065f3114063136313136315f33311d3105310931313031060a310631313331373133315f043144313135313f0431333104053104303104310438310406313331013105313130310114313031313a313305343133383136313136313d34315431043135313104313504310a31310431605f08513131053134300525313130315f0d0931325f310531313431320b31323106310731053031320531323131083132313a31064a310131313331090c3106310761060d5f3106313105311c0131073107313231310631320631323131443132310731320531323105303132093132310a31373131333140343107313101310705320a05093134313132310632310a3161050c31313431300d313031313a313831300561073130313111313405313d310531323131653132383132313133313205313a313132313d32310d31313231423105310106313c31313731070131333113310531313031060131063131013133313d313234313231313f313207313231083105313132310c0d312e310532313305383133613106313135310841313a31300538313106310106312031311a315f313b313201313231310a313233313231310c050632310131313231250531063105313531315f31353a314e3131333109310531340a3121313130313701313331013132313138313237313231313431320921313444310531310f31435f3134313231093131323133053138313132313706323136323135313132313e32315f310c315f31313731063b313331310131203c3106313101310136313331313631283132310c323161313132313332315f31323134313132313932313b3131323106313431011d3133313101310134313501
  | 63 => 0x310449050405933131060a31316104310704310604313145610531040731314231090431050683310904113104016131613104010b313104053131330431310104060c050704311040310434113131040401303131040731310504313118333110310504053131330431311a3f313137313706313106043131171c31313338313831044e4a3131040604050104313133100504313106053131043a3131973e3104313107063131113a31313d64313104040136313133013131200431313a3631060959313136043104260531310401310a31310420313134043131395f31313607043031311a343131331d31310c333105313133043131603031313b0f31310631123704063004310405083131040531053131043531310904313130063131453104343104340b3105291731313304310631311b04313133093131045d3131210c3104301731310413313130043131300535043131333c3131040a313135343104313138013131150531313339313104044d333131341631313e0431310144318304313e04313113343131040b313130310434313134383131013331313704310531313309313135203131010431313431170431313049313133373131423331040501313104333131010431310a6031043131523f3131193431313a3331313305253731313304313138303131045f318331313e343131360431310c3931310a7708310732313149053131050631310731060531050c0631070877313143323106313109073131325631310605313133310532313109333131328331313030310761303106320a310534323131333431323105340531313330313144063131323107343131343231313f333131320131063131320831313c323131061b31310705301d310a0518310c320731314a013106313101013131323731313a323131383130053105321231313732313106383132313147363131370531313314313132053131325831313e3231310c0a313110315934313134323131335f3131323331133131300531313307313132303131343132093131421a31311b0631313332310831053205313133153131090831313031340b31311c3231051a083131323a313405313032313137013131323a31310131320a31310130313106333131353231310c0531050638313132613131680c313031315f5f31313205313133323131013105093131323331311e323131143f31323131013831313559313134333131320932353131303a3131050a31310132310531313332313161143131325c31313706523231313b09313132343131331b3130313101333131323531312b3231316832313101063131374131313538313132313f6131313236313118323131615f313531313261313162323131333531310131013331314632313113343131323565
  | 64 => 0x3331050b06040760060904313106073107603031050405310731040c5f3131075f04310504313104051805313104843131040931040530313031310105313160040c0504310104310a04310104313104043131040531310f3104073131345f31100504313130223104313104083131370831313030313133310a3431313c3331310438310409303140313101203131331004310b04313104310506313104013104144c31050704315f31310104313104043131043e31318331045f3131013a31063104073631314a040630313133043131400431313a2f310431313317313136073131010531313431370431313030313107333131041c3130313165013131015931043005310530040d0831313d0431050a043131305f3104313104063131456031310a3d31313331350431312c33310605013131043c3105313137303131240c040631044905311b3131341f313130053131010431310431303a3131373531040f083131330431063131353331310404313133103131013104333131152531313a4031060413310631313330313130473131300c313161313e04313133373105040531311d34315f313136303131345f3131580431313731013531310442310431310412313135313361313101303104353831310104310631313704313133053131013531313a310c3931314b043131340431313533310431310452313106313030310e0508310d31310f0531310e300531053031311405010531310c433106320f31310617313031313e0c313133153131373231313231330731313230310731313238313133073201313130333131051e31313732310531310d32313132303131380731310131304231313332313147323131345f31323131323731310f0531055f133131323152193131324a3106321031053433312f313114303131381f05313230313136053205313137593131010631313332312231313432313132050a053131200131063131321531310e0c31313705313142317830313101323131053631313234310531313f143131340a3131245f31313331303231316833310805323131110931053105323031310a6531313016313133314f353131503231315f133131320131013131330131310c1731313a06313108310f3231313335313e053105323131320564053131325f3131323c3131330a313831310133313101323131323031315f313237313162083131013931310132313031312f32313132093131060531310b316132313101013105010531313230313d31313d443131370631312532313132313456313132333131323d3131455331333131365f31310131010d31314c32310a3131533231313205313132623131013132303131010131314b3231313337313231313233313101343131333b313117313433313165320c
  | 65 => 0x3331310705040b31043131043106043131053d310c313106040a34310131314230310483310805310504310a043f0c310806043107313133310407310431310404340c0405310407070806313431313804053104310504315f313134310409311004053104313104050104310531318712313133310c5c314431313c31330731310504313f05313631040b310431310434310407311105310531310f310630310454143136313133060534310131313004313104313004310c313183313a333106043101040507313631311531075b313104053104313139310904313331313607313133310434310431313431330431310761313831313b31233331363131013f043105040f5f310605043a31051b313104063104313104313404310f3131454006313431040a3104313133313e0431053d41310531313d31084431933131840c3c04310631313331040931043131040831310631343531143131373135333104440f3108313101313030316131313304313104313e04310631310e31040131313e423130313130040c0531093131342f31310131043e310431313331370431050f04310531310b31048d310431313660313134313309313631312d3142343104313104315f0431413131603104333104380c310631313a31064c313531313305313138313401313c313141315f383131333b31043131043152373160313101310b653132310632310132310131313305313130050661313431310831433031060534310f31310707221031013131063031315f3132333105313132310f3231073131013140083106313133310a39310507063105313144313238313231313232053132310532310931315f31323431312b05314e31311531375231333131610506313405323c310a3131323136323131050c310931313a310e3631303131381f31052e310605310531315f31383631310a32315f3131333132303132313132055f0a3105313130313e4c310c31313407313132313332310631310931323e313132053132313132313432313331313b3b31313331100a313c31310131333431081e053130310534050d58310531315f06313132310832311a313150313210313109383132313132310105313431313f26313101315f34310e3131333135833147310530313205310531313231403231310601310131313331330831063131643031313531483a311131314031343331313032311331313431325f3132313132093131053135063126313135313309313132013132313132310a32315f31313706313130313242313231313231573231313418313331312f3111063134313101310932310d31313331323431323131323031310a313016310131315f31683331310635310c31314831353b310631313332313132310132310e31310631322d61
  | 66 => 0x3104046031310520310404380531063006080631040131310912313104343131070404054e0731310f0404315f01313107310549043106040531090731313304040708045f11053104603131056231310a313e303131043f31310a3331310437043185043131343704310f0431310633064631311a3331310538313163343131373005310604043105853131070431313104043005310c343131043031313d06103137343131042131318333313104830b043131615f3131340431310a3331310631050a043101040531011131313334043431310509313104063131013e31310a2031310493313101093131043a313131310c04313130333131330431313b063106110504312704310541a204313433041305310a053131040d3131464131310530313104063131013e313104093131043108043131343a3131303331313d0b0c1731311304313134053131080431313131045731313506313104083131330105310106313133433131303831313401340431313a0c313106043131245f313135040431340b313110043131063731310631063a31314e333131333531310134313104013131110105310434313133373037313104013131303d3131353f31310431340431310130043106333131463a3a3331313604313135343131093331310401313134333131045f3131363d31313131355f3131043531313e363131040a5f303131050631313e253131323831310d3130053131342531310b323131063331053414073130320631050f31311a3205083131070c31313234313133013131070630060531320931314207313132010732313130073131063231310a0131313705313161323131303b31310732313105313248313133403131323c313106610531090e3131055f3131323405315f363a0c3131060131310d3731313240313106323131306131310a3231315a3431313131053431311032313147373131333205623131340a3131320d3131050c31313131063d313132683131303331313234313147323131301731313032313109330907313106323131330a31313f32313108053131150831310d35053130053131053143063131050c313101373131320131313e320531515f3131343231312b14203d313109323131533331311432313131053234313101333131050631310901050a313132303131345f3131321f31313532313105343131123231310837313131313a333131383231315f353131343209318305313130323131353831310132320931313433313105533131060f3131050131313236313106193131323e3131313158323131372531311a3231310c285f0631314e323131393331313432313131313261313140013131325f3131330f3131301031313239313162433131320146323131341931313032313106093117
  | 67 => 0x31040631043a0605310407050433451f06081e0406310431091205043131313107040501040531310f04010a043131310731313105010401053131310907330504075f240804313104603305313131310a3104315f30050431313131330530370431053133040637043131310f040733063004333131313105610434313131313030040a05313131053b040131313131310431310433733431313131045f0510103104310130050431313131330509040b045f5f3131313136040b333131313106313131050a045f0531313136113334043a3305313131310433833e313131310a334004313131315409053a31313131313131310c0430333131313105043b01310605041105044431053131443004330413223305313131040d46413131313105372a04313131315944330431313131043131310804053a3131313133373d830c170408313131313305040131313131313131310430353031313131043533050531313101343304313131310133340401333a1b3131313134040562313131315104063504313131100405373131313106313131065a0433313131310536043431313131045430010531313104583337400a3304313131315f33353f313131310431313160040524043131313304463a33050453313131313d3b04333131313104350633313131310430363d313131313131313134330135313131313815050483300e053131313130333238313131310d3105313205062831313131323e01333105313155140832063131310537663205323a0d313131310132330531313131070631318d06073b3131313101073208070105513131313106055f173131313133050132313131313801093231313131053131310d323340313131312a32015f05313131093233053131313177325f3630333207313131310d5f05403131313106570562313131310a050734313131313131313105120132313131310b3433320532063d313131316432330531313131313131310630320931313131333f32343131313132053007313131313230013309073d3231313131055b3f323131313108055f06313131310d3208330531313105313131350632053131313101333201313131313233510131313131323a050920420532313131313305263231313131310531310e3261333131313105321122050a3230313131312c30320531313131325f33343131313132333037313131313131313133343832313131315f0834320931053133051c32313131315f100132303206333131313105320a01313131310501323631313131063b320531313131313131313235370131313131323601613006053231313131330534323131313131313131053240013131313134323305313131310110323931313131623332653233340131313131323a05013131315f
  | 68 => 0x3106040631070401061e063109053131070504310f010431073105040531090431043a010b0405120530043101343131430431311d0431313131045f3131040604340831040131310a04340531310a010405300604310f070604313105043131103731310f1e31310431303f31314037313139043131303304333131043431313004053105043131313104373131043310040105313146090b5f31312a3431310405313104063131313105343131068804310161313134830a043131373331310631050405310104040f3131043831310a013131013331313131363831313336073104073131043407303131333e3131050a3131303a31313131303331310604310511043131300404340531045f3131052a31313435313104310833313101453131040e313104336805313137413131065f3131443031313131303a313137040c043131300431313131043a313104180531012e3131013c013431310633313104063131045f3131313106083131350131313443313133083304313101043131350604311005313106310604313133043131044a313104015f303131301f3131050431310a043131313104333131043431310a013131583751093131333f31310431603331310635340431313504313104063131042a3131313135013131373305310f043131013a045331310433313135333131103d3131313133353131015f320e3131324c31310d053e0631310b303131380806310566053231314d323131063e0531053831313131303031310c333131013231313732323031313201313107313207313132330705313106a031315f0131313409313105310d3231312a323131053b053138010a073131016131310632313161323131313132403131322e0531093231315f323214313132333131060531310a0731313131053031310b383131075f313105360501313161063131570931315f3431313131013231313432050631313732313131313233313132013131343d31313742099b313133853131323d3131320131313131301c31313f3431315d0131310a33153231315b323131083231310d323131053132383131320631316a68313130332005313134263131320931310605313131313415313133093131050631313a22063231313832313131310e32313105320517313132343131355f3131385f31313131093531315f06313132333131322f0106313130013131013431313337313131313432313101320905443631313401303231310532313105343131324331313131343331313d373131063231315f3232333131320131316a3631313b3e31313131355f3131361e38053131010631313131333231310632313132093131325f3f06313136333131343231313e3231313131320c3131320a3131063931313361336231313a013121
  | 69 => 0x31050401330c043131043184070405313112040705050431050431010c310131060408313104315f043101310405313009043331310431450431373131843142313805040831333109220433013104310b333104073105313106310501313331050504313133310833310931310431050131043131053130053125313133310104050731040631303331113131073104043130310405310905316231313331040a8407040f3109313130310d053104313130313330313031313a313807313431100405313104313304313331313431370f3130313104310504310531313031330405313804313b3131333134083105310415310c043137313105310433313c31333130043101050406070431310c31330505303131333104073104313193310531300417053104310504313433313c313138315f343104313104314e05310c310431063104373134603164313101310404310531048331330131333131063104313331045f310531310c3105343133310505310433310a313133310638310431060431018331053104250505043133310504313006310a3104333134043105310431303104053106053109313133313804310631313631340131853131393136070604333831043131043160063159313134310501313331310431333431503107310131310431050431053131123133053114313133310133313431313b310531040610830435310406312604311331310405050b310631043431330431303104311331040631050a3105313119313304050d310433310133313a313108314531300406053104310504310a33310631310104344a31043131043101053134313504333131043150043135313134313a3c3105313104313304313331313d31010c0617043110310413310431310931603731053131063133083104313101313c3133040934310431310431053a313331050531063331353131333108013137310431343104053190053137313133310404310131310c313806313531313431043135313301310c3131303135373104313130313706313331311d31330a310431303104313118044e30040b310504314a103104313130311a06315431313431210604050547313331040131330431303131043130063105313130313404313331050509313133310433310431313031050a3106313105313405310431313331373106310a35310431310431010531353131343133463104313104313634315f31040e310a043138313136310405314831040c313304311f31315531043c3101313f310531313e313330313331310f311d333136313152310409310431313a313305043130333134313133311a0431053131043128053130313139315d333135310431303131353101233101313105313504313331313e313638314131310131048331303105053132050506313133313430072531313031321c3132310505315f0d5031333031063109323101383118310a070505013132313132313330310d310631073131110505503105313107313205050f313133313009310831311131323130313205310c310505313c33313231312031323c312431310631300531323107080609050543310505310832310f3131323138093106313134310105313731073133313106313a303107313101313206310531313431330a31333131443132313331063b310531313231053731333105053134333132313132313e483134310a313731313231480531303131333140013107313132313c32315f313105312305050a06323101310c33313215310531110c313405310931050531323331343161310c313137313206313231310531300d3133313107313234313231313a31383132050506313331310b3133323137313132313d0b3105313107310532313331053106313133313433310a31315f313232313431310531370531013131333132050532313133313833310a3131323105643132313105313005310c313132314206323130073165313109310632310731313231330631013131303134323101311331053131473132073132313130310a333106313130313201313231310131330505314d333132313132313c063105313134310a053132313132313b33310e31083105050630313315310831313231060d313231313c310561310531313231330505310833310d313133310b32310531313231300531063131053101323150313031303131063132353132313105310806313331313431324631323131013101310f31050b3132313132313330310631313331345b3132313132313f013133313130050532313331310131321d3134313133314d32310531310631321731333105310a313133313233313231310131353a31303131053132053132313133310931323108343130313135313832316231313231330a310131313c313b3231063132310531313a3133013133313138313232313d31310131353531403131343132092e31320c310131313c313509313231311031321c313331313831330e31323133313231313031050d310531313231330531323131333168333135313132313706093130053136310505313233314031314731353231613131533132053145310c3133313158313236313231313731090e310531315f31323031323131013164303106313132313432310d313110315f0131053131323133323133313136310d3133314032310531313d313234313331313531303231413131333132013105313a31323131053101053134313132313938313231310131430c3161313132310131323133363134313147311c3231363131323105483133313148313332310168
  | 70 => 0x3105043a3104313031120407050431010604083104313331090412310431343107310431300407310f310431333101310704310f04563105050431453184314231420504093304290b0131043106310505050431303109313431043105314c3130310b31053104311d31073160313331313331073104312131303105313331010405073145311131043133310531a3310a60070431373133313331043134315f04073101310131040434310531333104063130311a310431053130315331343110040531043101310f315f31043105310405310e31303104313a3133310531373104313331053137310431073106313304313b3185310a310431053133313c313631380406070431050545310731043131610433050431373124313431043133101331043134313331333104310631300b31043133313c31343104310a3105310431063137315731043105313331303131123104310c313405053104313d310604053134315f310404833133310531040a310f310731333133310131383104310604313d04253105050431010407314a043133310531093104310631013133310a042031043133313331093104313a31043d31053133313831363134313931360706043631043160310131053133313407310131043105310531143104313031053104310131593101313331053150313104315d3107313331333101313b310631040610040631263104050504333130043113310a31053104310d3101313d3105043531043106310131333104310931040c3130310831330433312031303145313704060504310a314131103104313333313031043130310131053104310e3106310431333138314a31043140313431050431503134313a31043133313d31010c061731133104313431053133310431310104343104310505053106310431080505310431063101311731333105313c343104313a31333133313531243137310431333105313a3104310131063133313133310431353106313831043133316104013105313331043123313831343104053158313731043101313331053104314531043134043331103104310631353106040505043331353104313031373105314004063104310505053101313431014731333104313031363155310431333105050931203104310a313331053104313106313a3104313331333135310431343133310431303161310c313431333137353104311a3135310531043134312531040e310a3101313304333130313631353831053133310431143134310931043104313831093105310431833106315f31313e31333105310631523104313a3133050431383183311a310431333105313a043135312331333133310a3112314b31333134310431103135310531333135313135315f315f3135313e3136310a31044b313331050506315f0725311c3132310d3331400932313a0a07050531323107312105050733313406303132310c31050505323107310c310131323105310131063107313031053105050f310931343131303132050531303120313231063133310731013130313231333130310131320931053133313231073130310131323107080633050531083132314a313e313307310131303107310631053133313031573105313231063164314131323105310505313a3107313231343133310531323110310631323105050531623132310a0a31333105315f3101310731323133310631323137313331333132310f31343131323105313331403132313c3106310505050a060c0f3132110c3133050531323a310c310631323133314c314231323106310131613136310a31053133313431313731323134310531053132313a3138313205053133315f3132313431073136053106312c310a31323133310531373150313331053137313431433132313331313331343101313231473137313331320505323134310a313031323105310c310632315f310931333132313e3101311b313331063132313d3109310531323142093107313231053105310a313231013113310531073132313d310631013132313105313d3132316131243133313231343147313231053109311e31323101313333313231303130313c3132313331013108310505153108310d31323138310531050531083106313831323133310531303106313305053101313c313a3132313333310131323135314f3105313231503134316131013132310631203101313231310f31053132310c3130313731323105313e313231513105310531323101316506313231053148315b313231643133313139050531333132310931303106313205310a31083132313431333105313231323133310531343132310131083133313133313231063135310831323133310831323134310f313331323106310131643231053133315f31323109310631053134310931323105310531623132312f31313a31333138313231013135313431320933313231353136311031323133311130313231343105310531323106310f3105310131143132310631333105313231313031063132313331333101313231370609313331053132313531383122313233313431013132310e31053133313231323105313331403132315f31373105313105313231373117316831323105311c33310631323137310131053132314c31312a313031363132310531373135313205053134311e31013132313331363101323142313431333132314131063109313531323105313531373132310c3133313132315f3140311c31323105313331013111310531323139310a31433132310505313431323136314831333132310109
  | 71 => 0x310a060404050633313131310504041206371e010604043104053433313131310707050404313131855606083131313107313131050404070431313106091704310404053008010609310531043301050506330404313131570a013431313131300404333131313105013304313131313131313104333005313131313304045f0408332e080531315f040401053131310a04043133090528313131310430060e043105316133060431313131333005300604048d313131311a333404313131311033370531313131045f050a313131310431313139053833313131310540333731313131300404060431313134050933040605383131313130040434313131313404041e0531313106330104043131313105313104833734053131310c04043310040431330b05063131313104073d090b06300404313131333005343131313104340501313131316004040131313131313104310530333031313131045f1013043131310105413331313131053433070a04044b313131310705383331313131063131310504040904313131015f340404050f333131313105040438313131310a25014d313131310405373331313131043131310c0d3c3431313131303301360731053104330705313131313304043407075746313131310433303e3131313105343304313131310106153a31313131313131313337362e3131313138090104310d05311104040504063131330605040430220f053131310a040405313131310530333831313131043435350531313104313131333e0504313131312f140d4531053131040134100531313101040433330b053f3131313104370a413131313106333004043131313310053031313131053131310104043331313131053733040c0404353131313113010a0404313131313131310401333f31313131503404080504043101052e33313131310406333c013938043131313101055c333131313104050633313131310504040c313131313131313106330805313131313335340104313131080134383131313140333d050504330131313131060a1f043131313130090604043105314a05443331313131063131310604040c04313131553334043131313104093301313131313604045f340540333131313104303301313131310504040631313131203a0b04313131313131313104060535313131313e363734313131310a330134313131313358383753340904313131311a33363f3131313104313131330a050431313131423d353501040405313131313335050431313131045f061031313131093304053131313131313131064330013131313104373433053131313404043331313131055f333a04415c34313131312304353331313131333a0506313131310430013d313131313131313135353336313131314283010132050e33313131310532174c313131310d3105315f33060509313131321a053031313105305f0832073105313a33070505323201313131310707063231313131060a491105313131323313053131313131053131410e303205313131340520333131313133320530313131310637473209335f053131313133323206313131310705313132340707053131312d0532330707050831313131320109a0313131315f080105313131313334050931313131053131310d32323331313131050c3332313131310537330131313131323806010a0507323131313105303301313131310632323b313131312b05343231313131313131313201303c313131313432320505313131090532330c31313105013332323814613131313106053233313131310601050d31313131320134193131313131313131050a33323131313134015f3831313131070730343131313101323236053433373131313132060c40313131310105093231313131055f33343131313131313131013232373131313133343d3205320638313131315f3719323131313106313131320c053e313131310732320f31313131013334053131313132370542095541323131313106330f0531313131133336053131313107323210313131313131313143381c3331313131323f33343131313138653032313131313c051b333332323031313131305b373231313131083232053131313115010532313131310531313132053533313131310532320a310531316a06303a0531313132050a33333005323131313109343e0f31313131320c09353131313101053233313131313131313101683437313131313233060531313131053c333231313131433a015f06323233313131310538333231313131313131310e3232063131313134332232050633623131313108323234313131313005303331313131053833063131313131313131353301323131313133060508313131313255050c313131311232320101330605313131313230050f3131313135350132313131314e333a3731313131313131315f3232353131313130053732093105315f331c32313131313334055f30320636313131310d333032313131310536335f313131311432324331313131313131313321340131313131323d363706313131063232380531313109053432320905063131313134323201313131313433110531313131323b053e31313131313131310f405f32313131313a363306333405323131313130060130313131313131313105323237313131313a534332053131313205093331313131053232621c3835353131313132361533313131310105323331313131053e3332313131313131313132333805313131313332320131313131063c014331313131323334050501333231313131343a120131313162
  | 72 => 0x3104043a3131052031040433053106010608063104013131091231310433313107040405530731310f04043134013131073105010431060405310907313105043105421b090404050b31050631310430050404313b09313101043131053431313a0b3131050431311d073131600431313131040531310f093131040a31313305040708043011053104300631058631310a075f5931310433313133053131045f043133043131080104313404313133050639313133043131058f31314104313110053131043731310f5f31310405313104313e043131053f31313a33313130373131833331313404313130063131303304463131613331310405313101343131343d05310604043105373131070431313104043305310c373131043431313033103101303131043331313305313104300b043131425f31312a04313133343131040631313033313104053131015f313131310507313104340531060b3131040104313704313105060431073331310b070a33313107043131344b3131063331310631050a043101040531011104310504043a31310509313104333131013831310a33313104303131010931310433313104310c0431313338313105343131393607040405313130013131040731313334073431310405313105463131043e313105043131400f313101043131053a31313131305d313130333131330531313b0431061105043127043105303704313304041305310a053131040d3131015f3131053431310406313135383131043531310431080431312f330431330431310645310404330531014431310401313134333449313104333131330531310441313106040431095f31315f04313133053131053101503131343a3131303331313d040c173131130404313305313108043131310404343131553a0531043f313105300531500631310401313101333131043c4a043131013431310604313124333131043d31310501313104333131060a31313131330531313530313138013131330504310804313133053131053831313401053531313a043131390831310504313130040431370b3131100404310633313106050601043133353131051d313137043104044e3131374a053104013131340d340a31310430313145333131045f313105093131200431310a063131050431313131043a31314e33313133353131013431313305313104013131163431313337300431313305313105043131353f313104313704313101330431330431313635330531313504313114013131330431310459313133053131045f31310630313131310633313104013131521531313a330531343831310504313130333131463a04333131365331310434313112333131383031310433313133053131043d31313131350431311e3531313e36313105613234310705063131323331311c1431310d3133050931323a0a050b493131320531053032073133050631053231311a07050831310732313101093131053231310607053132053131050f313132083131313130320531341431310c323131013331313401313106323131330531310932090531313a30313132343131330531310706320605312d093131320731313e33070131313233313106053131320131313305313161063131303231313305313105310d3a313105323131343331314432313105103131323b0531090e3131325f0a3231310551313137323131085f3131063331312b323131303b31310f32313131313248313133403131323c31312725050a090e0c3105321131303305313432320c313106013131325f313130333131065c3131323331310a05313132303131313105323131343031310b3231313a383105073031313305313105343131013605063131320a313150373131324031310132313105143131463231315a343131313133343131013231314737313133320539313130323131340d31310532313106313261313107333131320531316101313133053131323d31314f30313132420932313133053131053231313701313113053131073d313132063131330531313131013d3131320c3131073331313234313147323131300131310a32313162333f3c31313d323131330531313f32313108053131150831310d3405313305313105313206313105383131323331310130313130330531325f31313c3a3131323320323131093331313332313135013131323331310134313106353131013331313131435f313132053131053731313201313105323131515f313134323131050a063d313105323131533331316432313131050e01313133323131050631310932050a313108303131325f313105343131535f31310501313112333131320631313131333231315f3531315f323131330531313234313112333131320531310101330531313230313134093131320531313532313133343131053231313037313131313a33313138323131013531313432093133053131350631315f323131330530093131333231310536313106323131053531311434313106193131054331313131304c3131323331313305313132370631063331310932313135383131643232303131343331313205313130193131330531313236313137303131323e313131315832313137203131613231316a065506313130333131333231310112313131310530313136323131063731313532053132343131050631313233313136011c33313132193131343531313233313101303131053231313933313134323131313132053131400131313201313133053131068a31313239313105433131320105323131340a3131303231310501310a
  | 73 => 0x3031060404240605423107040401315f0609310606040431093005335d31043107340504040507310f0531040431333107313331050431300531083131043105830404313106310f0b0404310533313005333104043183313114310404310f313104040533311c313104315f37310531933105313105315f3c3106313108310b040c31340831303104303105063108310a04043131343133103104313105315f043105313105310404312031311531040604310605313731313331235b31073110053137093104313111310905310431043108313130310404319e313140313708315f31310431373331343131043133040a31331e312731310531343431333131040409053101310504040d38311b3130072031040131070f314131310a3133100404313106313315310431310531303105310404313331313031340431013104140507123134310405315f0c313331343104313133313405310431310131050431013131303104043141313134310431043101303105313104313307313a31063133310504310605313d31310431050406310507315d31040731380f3134310a23313001310431311631330a31043104314031313631380431333131333136073105310405311d343130313101313431093130053104313133313e3031043105333104043134313130313a33310631333154313104313306313831310431063031053111040409430506313104310b040d3134053114310433310606315f31050a313c8331043131343105333104310431063131083133043105313105314560310131040c31443331103104063133311c05330a310431310531413031333106053104043133313109310404313c31053135313104313a163134313137311b0c0404330a31013131040434343133311b3133310433313a053101313134310505040431310f31050d3104313101313c31013134043105313101313304313531040f310533310631040a31013031053106310431310531060f3104313135312e043110313134310404313331313331043133311525313c3131043105333101313135060404310531313d05040431423106059331310431350c3133313133312830310c310433314a053109313106310531013105333104313130310a453137310504043537312831310431053331343133314031315a313334310531313631345f3104313105315f113104313158313731513104043134313133313f353142310431123131013133043105313105313531043101353133313104310d05310a310437313c0531063131333119383115310631043131353106333104313137313305313031310431055f3136313104313a310c315361313531313b313339315f31313531333a3104313105313d60313331043133313133313534316231310f310431320e05333138313132314c013105310d3105313105310a0a051731311a313034053231313831340631323105333106053331320a310131310631323231433106013106053109310533313830312a3164310c313106313033313231313e31331531453131303132073105313105313231053130013133313132311d05310731073134053132314e1631063131323133071205330931073131053106063133313105310908313231313431300531323105310631310131323231013131663132613107310533313b05310131313831053101310533313231313031010a313231310131323231053131013132323101311431083131323140303133313132316505311331093431051131373131063132313231642b3105313132313336310c310630053306311f3131053130303133312f3132313133313005313231316231381f053031313231112e31333131323136053331090731343131073105333106313157310533313231310131343431323132310531310531323231013131343132050a3132323106313137313232313031063115313132313339310531313231010c3105313105313d5b313c313137314231613101053132313133318b0d3132313105310a42313331313231010531343105314931310f310534313d31313f31340a313231315d3125333132313107313331013132323134313105313232313331080531321c310b310d16313205313731053134313132310538310631313231303c3116313115310110310131313031333137313338313231310531013531323131323134343105310632313306310a313f310131313431090131333131333101173106313133311605313231313a3105310f313232313831313831323231353132051d31310631320831333131333132053231302031353131323134333114313135310533313831313831013c31053101313231310531350a313231310131013331353131323133093105313132310131053130273133313130312b0531263131013134053132313133313739313231323143313134313232313a313106313209310531310531364531323131343101313031320531063131333132323112310532313409310b313132310533310f31333164313134313301313531313d3137063130313137313232310b313109313231323133353130313132310156313331310531360c313331313b313e0531533105313231313531053031323131363101313831330c3132313105311b303132313231333131333132053130313153313205313031313231050131143131323112313f313017313a313136313330316131313431323231203131063132323137314431053131323101303151313132311b06313031311d31396131333131333165313331655f313231313a31053331325f
  | 74 => 0x3331060404240605420a30310504045f0609310606040431043031050b3101310730050404050731315631103031043107313431050431450431123131303104300404313106310f093105310405310c0518310404318331311a3134053104313104040534311c31050631040431303130310531313331303c31303131043101040c31010831453131040401053101310a0404313101311e3f3106313107310804310531310531042f3104313108313006043106053101313133310404310a311005315f093104310407310606315f310431083131013133013104313140313708315f31310431550431343131213133040a31381e3127313104313434313331310404090531343106053104043101313407203104013134053141313104313310040431310631360d313431314631303105310404313031313031343431043104140507123117313104315f0a313331303104310515313019310e3131013101043101313142313307310431313431013104314b303133313137313304313a31063130310504310604313d31312531040406313307313631050431380d3134310a23314d36310431040131330631013104311731310731343831333131333136073105310405311d343113313104313431093146053104313133313e1c311e3105073104043130313127313a333104314331363131373107043138313101310440310531110404090431353131103104040d3130053114313104310c30310131050a31383531043104343135053101310431063131083104013104313101314560310131040c31010531063131043133311c053f0a310431040931410631333106053104043135313144311201310431053101313104313304313431313731040c0404350a31383131303104043105311b311f310461313f0131303131343130050404313134313311313d313101313c3139310404313331310131333a313531040f31052e3106310504315f30315f3106310431313331065f315f313135310104313a313108313840313331313331203104311525313431310c3104333108313136060404310531310e31051c31043106055f3131043106043105313133310430310c31040b31010a310631310431013101313301310431312b3106063137310504041d3d312831313a3104043134314a313b3131013135343114313136313434310431313331340c310a313106313731343104333130313133313f3531423104311231310131040c310431313d3135310431013a3137313135310404310631042e310105310631313331303831303106310431314331063331433131373133053134313104313304313631315f313a314131343431333131043133393110313106311b393104313130313d0a3133310431013131353136343104313101310131300e05553154310532311930315b310d3105313105310a093149313101311c320530313165313207310531310531170532310c0a313831314d31320531063106013106053132313105310b0131533132310c31310631320531323131073133153134313132313006310731313731323105313434310a31313231013031103107313a053134314a05310131313231330712050109313231310c3112613133313105313208310a3131343130433132310531063131323133323101313161313230310731050931013a310631313831263139313232313431313031060631323131323106063133313101313232310131143137313106313c303133313132310c05311331093231050c310631055f3132313831642b3105313132313306310a310630050606313231310f31300d313331323166313106313201313231310a31381f053031310b313401310531313231360534313707313231315f314033315931313a3132323130313161313434313231383133313132313732311c3131343132050a3138303106313109313205310c31063115313130313e0e315f31313231010c310531313331305b31063131373142315531323231343131333106063132313105310a01314d313132310136313431053132313138313334313d31313f3134323138313101313233313231310631333132313051314231315b313232313331080531111c310b31310605323231093105315f31313431333831083131323130303132313115313a05311531310b31333130313232311e313134310135313231315f3135303105313132313357311b3101313231316131370a3133313133310132310631313c313235313231313a3101313231330631013131383132323135315f051d31313231230a310531313331320530316b3531013131323134333113313146313334313231310631010c3149313231333131333132303132313101311235313031311131123b3108313132312c3133316227313231311031173731213131353132323115313133313739313231013101313132313532313a31311d31320931053131053132453132313134310d31323136053106313133313232310b310536315f09310b313132314333313031573132313130316130313531313d3137063141313132313805314431315f31323106315336313b313132316b56313331310531300c313231313b313e0631533105315f313140313225313231313631013134053232311431311c3119133132310a3135313132313732310d3131533132053162313161313312313031313231143138313541313231313631330d310a313132313330315731313e3132323137317731333131333101063151313132310606313231313c314314313331313331013106313232314631313a310133313228
  | 75 => 0x3305310c5a0407043831050505043104060430040413043109040631040e043107903031310409310f2f1431310401310704310404313128053131040431314230310807093131300b3131100831313005051631310406313108053131334c31310905310505083131301c313148333130313108013131044531313015313104040504313108303104010431050507310a31315930313133103131304131310a040704142f3131060431312a0631313006070a3131301231313306313138343110041231042e043131040831313404310431310a0131313f04313133333131370831313304313137303131040431313304060431313406313130043131013c313151383106071031050545310734063130310505053131040f31313407313133103107010d313133153131364031310b310607313104063131013031310483310401043131060b310407043131410a31373131061931313405313130343131010431043407313101043131330531318331300131315333313130833131308331060431040431310f053131040431314a0430043105335f3104090431310633310a0495310439043131040731313404310431310701313138043131340131313607313136153131040131310601313134310401313101043131330131310104310505013131040931313033313133503101313104043131330631310434313115300431040406044d4f043104043131060408043131355c310405043131093d31050435310409043131040531043304310431310f01313133043131210631314534310505053131045f3131246431313331040e310430043131040a313134043106015631310438313134063131043431053131040431313a38313133333131090c0608313134063131010a31313549311b313134013131040531313f01313104050531351131310f0d3131330531313c31223931310433313130353131043731040804310505093104380431314a333106313157343131300f31310937313101043131093731314304313138353131013133583131350131313733313133063131302f3131040531314209313104353106043104043131350c313104043131303431310d0a31310405313110213131043104053131330431310455313134333105053431310a173131010531313330313831313a44313133503131353b313134303131010c31310a1131313430313137315f3831310435313133303131365f31043104060c313133043131303431313531305231314701313101343131400131046104313101483131330431315101310631313333313101363131605f31313305313104043131305f3131333331313a31340431315533313139043131094b31310434313109043131043031315d35310431311601313135333131364131310f3132050505050a3131073031310905310d313140093131060a31310d063131123031310607313134063131323231315f0505323131660131314f053131331931060f303131320c31050506313132073164310505053131071b313132323131331531310b06313132073131140831313231320631313c32313132303131123231070805050505314e1631310a30313133070101313132653131100e3131321831311e24313107193131384131312037310531313a303131321531313333313132323131013031313b0531310937313107312305313133013131065f3131343331310132313130333131343231313e343137313148303131406131313c01313101050531090c313132113105050531313231320a313120053131321a3131343231061001313132073131340631313234312f3131323231310f05313132323131381f313130013131012e3131344e31313605053f3131325f3131303331313237313106053131330631313d0731313c33312231313413313132343131370a3131320505073131013031310105313133013106313117343131334531313e1031315f0c3131383031313d323131300a31314231300d3131300931313301313134063131323431311d323131322931310632310531313d0731310f32313133333131340a313132323131100931313232313133314d3231313c1331311c3231313b1e3108340631310134310d0b323131300831050531423e3131384031313305313106323105050531315f103131061931313331081631313035313130303131615031313226313111053106320f3131353231323131100a313121323131373e31316517313132323131060531313232313101313f32313133483131343231313f3331773131010a3131320831313014313132050535313134323131323331313332313134053131323431314d09313132333101313132323131350a31313232313106303131343531313309313108013131013109383131320131310a303131325f313108303131385f3131331131313b103134313133333131323d313135403131320931313232313136343131323231312a313d3231310f303131333231310b2131050501313135323131323331313332313231314c3031313332313101353131370631313305313132363131380131313231323431313032313132093131373231310109313132403131355f3131324531053131323231311537313132323131013135393131063731311a013131304c310a3131061531313205313137343131320531313412313101343131333331310131400a31313233313130413131321931310c05313133353131123231313033315f31310a063131613f313161363131013231318334313139323131435f31315f3133343131183631310133313133016a
  | 76 => 0x31060406313105043107043305310604061e060404213131090531310433313107050431340631310f010431560531310731050404313317053109043131054231043301090504010b04051231310430055f043133013131010131310534313185043131050c31311d043131842f31313131044931310f043131330631310104044c08313304053104010631050431310a0430053131043331310a303131040504053406313108050431330731310608060431311a07313105043131335f313110303131040531310f1e313104613131043155303131053f31310e333131403731313a333131393731315f043131303304053131303331310438313101343131330405310653043105043131070131313131043305310c043131040531313033100436053131043331313036313104050b30313130053131330b31310a3431310405313130043131040631313b0431313131053031313334053106303131048304315b343131050704310733313134060a043131070131312304313137333131063105040431335f053101040431054a040f31310504313104333131010431310a333131040d313101053131043331310431334e3131363831310534313133360705040731314b043131049331311834073431310430313105463131333e3131050a31313315313134063131053a313131314504313130333131370431310a0531051104043127053106330404311130042205310a0431310430313133043131052a3131043c313101383131043531310431080531312f3304313e0831310645313104330531340431310405313108333005313104333131463f3131040531310630043109053131333e313144303131053101043131053a313138333131370b0c04313113330431300431310805313131310434313133040531043f31313404050401353131045f313134333131043c35333131013431310605313124333131040631310504313104333131060431313131060831310405313133013131350f0431330c31313443313105383131331d05043131331f313130043131055f313134060405356b31311005043106333131063106040431303531310504313133303131044e3131330405310401313105044c723131043031315f3331310401313105043131333531310a043131053731313131040531315a333131043531313634313135013131040531313334313104373337313151013131053d3131333f313104313805313101330431061231313d35010431313405313133043131350e31310406313109043131042a3131330431313131063331313501313143053131373305310f0431310530313146333131603a0433313123043131043431313b33313140053131043331313a013131043d313131313660313133353131353631310524300e313105173131303331051c0631310d05340609313e050a313349313106303131333207053807063105323131331b0543313107323131322731310532313106300531301331310530313133383131313152320531172031310c3231313e3331313205313106323131320731313732093c3131320531313334313132013131073155070531324e31313405313132330705313130333131065f31310a053131433231316105313133323131070631310531323a313105323131323331310632313105303131330605310901313105010a3231310551313139323131080a3131063331312b323131320531310f32313131313348313132403131053c313132010531095f0c3105321131323305315f3254333131065f31310d0531313233313106053131303331310a07313130053131313105323131333031310b323131053831310730313132613131053431313236053d3131330c3131340631310540313101323131051031313a32313165343131313132343131013231313237313134320506313133323131323831310532313106310605313132333131303e313132053131013831313405313133303131374233323131060f313105323131332a3131135f313107053131333031313261313131313a3d313105073131383331313f343131593231315d1b31310a32313130333205313101323131320631315b323131085f3131150531310d0805313032313105313a42313105383131343331313230313135330531010a31314d0531312b33200531310933313101323131340531313009313132343131060531313233313131313315313134063131053731313308313105323131330131313c3231310501063d313105323131323331313832313131310e3031313d32313105113131333205173131323031312c2b313132343131305f3131051c313112333131380c31313131373231315f353131333231315f0131310a05313132333131552f3131320534063131300531313301313106013131333231315f34313105323131333731313131323331313432313132353131613209055f32313144053131333231313406320631310d32313105363131333231310535313132343131066431313243313131314b053131343331311a0131313d37063106333131373231313205313164320c053131323331310e533131320531313c11313106053131330c31313b3e313131310f32313135013131403231313601830531313833313134323131010531313131053031313332313132373131053205314534313132013131623331313206343331313f15313138353131363331313201313105323131323331313e3231313131350c313132053131330a313132013131330131310f3931313c43313133610532313133123131013231313a613112
  | 77 => 0x3304310406300b310431040606054d5f06083030310443040621313104013131070450040531340704050431071631310709313141043131053134163131044230050831040804313131370531310a040504160431315434040131313b333131313105010431046030343131370431318d043131050c31313131040831313301040704303131938308040531300531310a073131040c313131313f0a31313404040a043105123131313109043131333006310a333131045f053031313a3831311005120131310504094531310434313104343131080631313131330431313037083731313e33313131312310313104330431045f31310a341e3331312783313131313405043104010525313156043131a0040531200531310431042e3131303310450731040931313131110931310704313107043131333404373131364e31310406040c05313025120431311741313155163131041331310531092d31313d04040104313414313131310534313130063131363731310433343031313304313106463131370431310531370131310407043104073131013807043131403031310a31345f31310633421231310434313104053131170631313131063331313936070431310539313104310401313133343131393331312f3e0522313134013131053154043131373a040631313633313150363131010431313131300131313b01300631310504313111052a090431040a043104053131090105043131140e31310531400b31310a045f01313104333131041204310630313131311304313109453004053101053131043104303131343331310e37053106040a053131043431310604590431310509040a31310801313105083131350431313131333731313d010c310814043104340a053131370431311b043131340a313104310434313130060506313104843131313105203131013c31318504313130330484313133013131043104063131375f34043131064a31310609313104353131313143353131330404053131103b313131311233313134083131341431310463255631310133313131042f04063101050430043105373131060531314b04313131310c3331310430370431310c5f31310431040f313134013131051731313604013031310434313105314f0a043104373035313128333131300431313843313131310436313101343034313104063131313106583131333731310f333131353f3306313101363131048e0431120131313131010431313635313130353131330c353031310904313104310433313138090504313106513131068d31310433313131313d3731313a330543313130043131313133093131043a3131043b313109333834313133063131313122153131363d30333131395d313104513131300131313131380431310924313105320e05090632073131340831310d15313105323131310537063131320e5f0531315f0f0531313132053131090b0531214d313107320a0b313132333131060730053131323805433131093231315c0705310c0531313131323e31310133153031313234313131313437313106323131063231313310323431310a063131070605313905313131310d3231313e3307310116053132070905313107323131310532343131050608323131340f3131053731313242313131313306313144323809313107323131053107383131325f313105103131060e1c3231314534313131310c5f3131303206073131323e313132333131086231313131093231310101050a313113073131093105073131343231310a323131063332093131053431310631010a05313230060531311f3231312f323131380131313131326531313a381f0531315f0631313131063231316136053101073131324007063131833231313131050b31315a340f323131303c3131225f31313209313131310134313133320531070631310a3234013131323331310622313115413131313101323131070e0c073131053231313131103731313242313132333131372333323131303431313131013231313301323731314314313105303131373231313131333f313132340a3231313b33313131313207313109333131775b31313f3241333131323b31310805061a313105321c3431310b06313105063131300131313131053231316530655a0531160531313131303031313233313132343131350630323131340a31313131263231311e333230313105353131400531313a323131313101333131320117323131064c31313131323a313101233131333831310132065b3131323f313135053131323731313131013331314032053138323131373432013131353331313131053831313228143431313032313101323131334831313131320d3131330c321131313438313131313532313109063131300631313201343a3131373231313131323331313037053231313c3b313101303131323331313131610131313432093231310535313131313234313133063131013331310f3205133131323031310531013231313043323a313138333131361631313032313131315b3d31313237065f31313233313131311a5f31310a323131013231310c1d323331313f3731313131343b3131323e0c13313153323131053231315f06313131313236313101013131320105310e300c323131143031310a3031313209313131313053313135320535313134303131313133323131360631310a363131323334303131333231313131053e3131343230403131323031313258313133343131313134323131330a063331310132313131316a33313132013131323a31310a093032313148333161
  | 78 => 0x310a041a31310604310504060531330406370504040531310916313104303131070704054c3005310f090431300131310731380404313a0a053133043131194231040901093104050b040c0931310408050604315f33313101053131055f31314b043131050131311d0431313405313131310405313105043131043031310604040806313004313104053131050431310a040559313104333131340531310406043149053131050704310106313150050604313133343131050431313c33313110a53131049331310f06313104013131043133303131343f043138333131333731313433043133373131050431310933040631313004313104303131303831313004313106300431050431310733313131050433053133043131043431310933100405183131043331310105313104090b063131366031312a333131333e31310401313140043131040b3131010431313131062e313104340531332331310407043133343131200104314133313133830a043131070531313704313106363131063109040431265f053133040431344a040531310504313104183131010431310a2505310405313101063131046431310431304e3131343831313c343131833607310405313105043131041231313d340733313104383131053431310433313105013131363331313d053131050731313131050431313033313136043131055f310d1204040605083131380404310605043306310a043131040131313e33313105303131043331315705313104383131043105093131063304314705313105453105043305313304313104a0313130338a0b31310435313133063131043b3131061c0431093431313b33313133433131053133043131303a31313d33313133010c043131134a3131330431310860313131310434313130040531043f31310a04050433353131045f31310d333131333c425f31313e053131063c3131383431310405313105043131040931310635313131310a05313104303131010f313134050431018e313111053131343831313d06050431310633313101043131054431313009043130053131100d0431060c313106315f040431353531311004313134303131044e313101040531040131310c045f053131043631313a3831310405313105043131203331310a043131050631313131043a313140333131043531313734313117053131040131310134313138373433313133443131054931310133313104310583313101330431010531310535330431313837313137333131330131310433313133043131043731310633313131313633313133013131055f313134330531330431310930313161333131333a045f31312304313104303131340431315f4531310436313133353131045431313131290931313535313133363131015f3005083105303131381005311c0531310d3109050931053a0a31550631310705313106320731080506310b3231311b0105343131073231313205313105323131060a313133343131050131310933313131053432053133063131053231310c333131050631310732313132053131053209013131320131310733313132303131070561330531320f3131050e313132330707313161013131061231310a343131330831313430313130323131330731310531323a3131063231313233313133323131070731313d3b0531330a31315a060a053131053031310132313108053131060131312b3231313238313141323131313134483131324031310c3c31313207053132010c311c32110532330531333261450531060531310d06313132223131060131313a3431310a0c3131373c31313131343231317c063131333231310b383131301e313132053131113431313236051031312c33313161053131053831314f053131053031314a3231313805313131313234313105323131323731313d32053631313032313132053131053231310631050131313233313101053131325f313101053131053d313134303131014209323131333c31310532313130333131133831310707313134333131323b31313131333d31314601313106333131333431311d323131330131310532313101333201313130323131320f31313032313108623131153231310d333131333231310531334231313238313135333131323031054033053133083131053a31313033203231310930313133323131143a31315f0c053132053131060831313234313131313716313109053131343731311b0631310832313106093131333231315f620605313105323131323031313032313131310c01313127323131320831311d3205063131323331312c053131322c313130053131055f31313535313134053131313130323131353531311832313106053131053431313233313130053131325f333f31310130313101333131333f31314632313133113131053231310133313131313233313133323131323531313732093121053131053631310f32313119053233313133323131053a313106323131052131313233313106053131053431313131054c313137333131340531313637063132330531333231313238313134320c093131320a3131335f313132063131332b31310635313150333131335f3131313133323131341d313101323131330b3432313150063131333231313630313131313230313109323131323731314332053133343131320931310933313132011c3031313d05313130363131060c3131320531310532313132013131373231313131010531313201313138013131320531313e01313113393131014331313461053231314c3331313432313135353101
  | 79 => 0x31045f0406310b303104050407050610060831311e043131091231310504313107043104050131310f043131380a313107312d05313106040531343031310a043105083a043104090b310705043104300504313130343131010431313b333131950b0531040531311d073131040b313131313b0431313001313109043131335f040704315724313104300431010531310a070f090431043331313f3031310401043104060531010d04310430313133070630313104093131053031310438313110053131300431310f4531311e043131043104303131303f31313340313130373131053931313437313114163131303304013131053431310433313107833131343a3105040a043105303131043431313104050431310a3731311e04313107331031071d043104333131010d313104300b043131303431312a043131360731310406043105363131040531310641313131313033313104340531380a3131041f043104163131070604310434313109010a0f313104533131343031313330313106314d05313101040531060a31310104043004310f33313104063131403031310a203131010431314209313105343131043104363131333831310433313139360704340405311c07313136043131333407343131360431310514313134043131050431310a013131010431313633313131310130313130333131241931313b04310630010504080431050b06063105040413043122353131040d313130303131053431312a043131018431313433313104310406313119330431040f313106453104050431311944313144043131343334303131050431310105313101343131060431314d1d3131830431313e06313105313e303131343a3131333731313d040c173131040831314e05313104353131310435043131553a05310934313130300531090104310401313105063131043c520431310f1b31310604313133623131040104310605313104013131394a31313131510c3131353031310635313133010431043431313343313104333131340c0530313104353131015631310433313135043104065f3131100431310537313106054730313105353131063331313704310460043131374a05310b0431313461340a3131723331315f3031311f34313105093131048331310a063131043331313131340431314e333131423631310134313106543131040131310a58313133373c043131380a313133043131063631310431040131311d330431043d313136353705313104473131353031310440313104013131060a31310439313155513131313133353131048431313d3731313a330531651a313106043131335f3131463a043031310106313104343131330f3131353731313304313110333131395d313131313433313101353131380a31310112323405310e05313132253131343e31310d313806053132090a053708313105303105323831310534063132053131015f05083131320d31313c093131323331310607310530323131050f3131533231313131050c3131340a3131323e31315f33313108293131063231313437313108320905313147063131323431314616313107060532310538073131093231313e330701313105323131060531315f3231313a053131013e313130323131340131310531420631310132313133013131443231318d053131323b05310138313132010a323131073331310132313145343131060831313225313161303131323e313131310a3231313340313130323131185f050a303431310f321131050931313432320c313114073131323031310534313106013131053231310a05313107323131313132333131340b3131321931313a38310506323131050131310b3231311236050631310132313130513131063231310132313109333131303231310a3c313131313c013131653231310734313133320530313106013131340d31313233313106310732313142333131063231310101313162343131323d313130373131324209323131833031313332313130343131130531315c303131320631314301313131313430313132093131333f313132343131325d3131301f313132303131013315063131323c313141333131323b313108050631320605310d34313108093131053130323131303831310532313109303131055f31313201313101303131323320323131050f3131013231313401313132303131090b3131062031310535313131310b343131323031310133313132103131323331310a5f3131323a313106090635313132333131305b3131323f313131053008313105323131643331314032050a313117343131325f313135333131353831313032313112343131303231313131320a3131683531313206313133013131373231310f333131353231310c010133313106323131343a3131373231310132313135383131053231313c3b31313131333431313832313101013131343209310c4405313506313132343131335f43093131065f31310530313132303131055631313c353131063a313138333131313154343131323331315b3d3131323706310537313130323131066131310132325d313105303131323331313f3731313405313111323131013031310c32313131313235313137683131323631310b065f063131053d3131363231310630313131311233313136323131205331313532053135323131860631313332313136091c3731310632313134303131333231310130313132333131164031313209313131314d323131405f313134323131330c31315f2d31313239313106333131320133323131471831313032313148333161
  | 80 => 0x310a330434303104040531310431330c063e093131053433060404303304313107073104313130040431053004333131073108052d303131050431313131040531040430080404318d08313131310530050631313131610404310733048a3131300404310531040131313048060531313131010433303131043f31313131065f04080c310431070508050804050631310a0404010f0431315f333131313109060431305504013131610c31313131500406043131313104013131333830013131103005313131420131310405140431310431334e040931315f05313131313337313106330534313133043131313104330433313131313934313105040c3331314d0404053104045f05313334830a313131050704051d31310436313131310c3310040430070431310133313131313d300b06053131310a34043152050401313104333131043106613131050416333131310404055f0431310545313131310705043133060441313101053131313133040a043131313104333131360b333a313106313805443d313105043131313104050405313104313338313106040a3431310a37313131313733313104343304313104310501043331310c0d31313131053607313704330131310406313131313d34070731313131053e3131330638043131050131313131063a31313733040131313131343b373831318333313131310413310d5a5f330e0631110404313131043004423131043105010531330430063131053c313131313505313104330504313104310908040531310833313131310b453105610405083131043431310431083368333131313101413131043417333131061c05313131340404314005043c3131053133373034313101043131313133280c040431313104343131053530333131313130040101313104013131313101050504040109043131340531313131333c3330313131315c333131346033353131040531310431331631313704340531313131043533043131066031313131340f0431053b04333131083431313131050405043131313104053131303337013131330931043105093304310a37044231310631053085333131060431313131340a31311104603831310434313131310905300531313131335f3131043453373131050404313131040531310633053431313131240409053131043331313131373431310438330431310a1f313131313837343531313131363f313133360442313104313401040531316033313131313535380431313131040631310f053e303131043c31313131053031313304340a31313131043305043131334d31313131343305313334303631310f0431313131333a045f31313131353331313004330131315f33313131311c3d3131045d01333131313138050410313105063131313127045f0531060531320831316806080531310d31133233493131321b0531313107073131051a30063131303031313131051d05343131313137323131013305433131060a310531310507053133320a5331313105063305323131330e313131310b3331310f3408053131453331313131473209323131313132773131370506303131070530330501313133323131313132330707313131310aa231310532493331315f08053131313030313132054632313105313307322231310d0531313131333231311e05373031310534313131310c050a053131313133093131323407323131063b31313131343231310f3e32613131313105210a333131303231313131320705311d0e321231310905313105313332333231313131323331310134334a31310633313131313430313105320b33313131313205363231310536313131310138313105550633313107323131313132360510313131310605313114320559313101053131313133343131323c0932313131315f06327a31313038313131313d32053031313131013231310c33053031310631374107053131063231313131325f31310132333c313132343131313101420946313131310507313132345f3231311332313131313201313106051534313105313332433d313132053131313133343131323305323131333631313131113334333131313137323131053b323331310830053106313832313101050608313105313301300a3131340531313131323031050b320511313132063131313130332033313131313e0b3131320630323131330c3131313132333131343533063131313105320b33313132343131313105063131320534323131057731313131080506053131313133323131013f323531313131050a323331310e3931313131053205323131313132343131373305013131320531313131330a31313032060531313131324833323131344031313131065f31310906300531310a32313131313201323731313131370831313032340a3131010a3131313105373131323b0a32313131311a33323a31313334313131313732093132060c3231315f45313131310b10303d31313131053205313330325f31310532313131313205313134330506313131310c32353531313233313131313637063141330544313106433131313134320c323131313132013131053742333131322b31313131403e313130323b53313131313224063231310f0531313131330134333131313106303131321a0932313131313405320631310535313131314332053133063e1831310132313131313261323a313131310133313135323364313135053131313133323131480c3237313131313e34335131311d32313131313201313105325f333131324e31313131341005423131313113053131323305323101
  | 81 => 0x310a04313753040504053083043131313105043105340401040a371d043131310630080431053131060431315f043a0809161204313131313131313106043042310405310804340637081b04313131310b0406310704050e05370604313131310506045f3131313104313131043030010105040831313131313131310433170104080707043131310805043105060401040530150431313106313131183304300a0407310f04093a300934043131313131313131300434060a3a333831313131106005043131313131313131140433370f06303331313131313131311204303304313131040930335f3304343131313104313131046139340e100409313131314a0445053104053105313131300a4933050430303131313131313131051f3d0431050431051d046104303c3431313131313131311e3304340436524e31313131045b068f0431313131313131160f045f040b053004313131313131310130330131043131340405090530070431313131053131313d0438330633360431313131063131314f3d050405040a39313131310531313106640a3339041134313131310405393d04313131313131310a3334380418060131313131313131313039043607310431374004980406050131313131313131313437043a043637333131313107073c333131313131313131600430330515343b3131313131313131333b2815310d0604300e01041104051231313131313105310b12060435043033313131310437130504313131053131313406043304010d0b0431313131313131053004453105043105080401044d3406043131313131043141330406043e4021313131315d0b370431313131313131313a34283a340605043131313131313131013d33010c04170c31313131313105315f0110044804051931313131313131313406333c3131043101010434040161013131313105313131093004330433340631313131040542080431313131313131373304430409013b313131313131313108343d013131313101040c0106303335313131313131313106040f0109013033313131313c09042e31050431043131310437064a100d0461313131310431313104344b010631053130103004060436333131313131313131063633040504593431313131050409303131313131313131053034040a04063831313131313131314433383731313131093304190438576131313131313131313435363f0414333631313131043131310405013c600a045f31313131043131310438393006553351313131313f040535313131313131313130303304140446333131313131313131303a34330531313139341a330f33366031313131313131313336833d34393e5d3131313104370134313131313131313106013535043038013131313131313131010104163005320c053131313131073108053d345f10320631053131313131313223300c0d313131435d063237320507313131310a310531013408320b32013331313131060a070531310531053131310a01013205320f3431313131313131310508473231053131053a3206320e483c3131313131313131013332143246370c313131310705063105013001305f063e31313131313131310905062b013432073131313107070109313131313131313134060f320632054231313131313131313044333231313131305f05320532340631313131053131313c30343209320e3e313131310a0530383131313131313131073332403206070731313131313131313b01326105310a313c32010509050e3205313131110531310532340630090a3231313131303a0c243131313131313131323407070d0632653131313131313131323a0c3831310531062a070707073233313131313131313132093334050e323c31313131053206303131313131313131336142326132010b313131313131313109333d320534373207313131313131310532063d41050d32313131313131313136320742063131310733650f060c323031313131313131313237300c303032343131313113370518313131313131313132303306013b323331313131313131313201613305313131363d01323432303c3131313131313131333f37320732523b313131310830050a06313131313131310632055f0d222e0531313131053131310132093305313131320a0d333d0532303131313131313131053506085234326131313131300c32013131313131313131320608010608324c313131313131313132090125313131310b3b1232013234333131313131313131010133323332013f3131313131310531303208060e1a373231313131313131315232332d0530063231313131050632573131313131313131320135352c33324831313131313131313233016831313131323335340a353238313131313131313132303a37013c323b313131310132051f31313131313131310838333201320933313131313131313101343732093131310c0d3234323c053531313131313131311c303243323834333131313140340932313131310531313142323733051a6132313131313131313133323637063131310532103606610f3231313131313131310632403e36533032313131310c0932353131313131313131323734060e5f325f3131313131313131321f330c323506303131313131313131090132013234053031313131313131311036325f3131313134323330053d303231313131313131314532013338333532313131314b053432313131313131313135325f391601353231313131313131313932340631313131323439011d4732013131313131313131320c650e344832333131315f
  | 82 => 0x315a043806043107310a3104314d0405060908041e31043104315d31213105310731043105040131343107310631043107083104313031050405310831063104310405300430310809110433050431300531043130310131303133310131043133040b3104310531053104310c3107313151313331043106315f31043133310f040c0731303124318304333104310e310a04070504333130313f310a310431600455313305343104310431053133313006313331043109311a3104313331013110050531333104310431013105315f31045f3160313a313331333140311431373106310431053107041c3108313031330431013105315f3130313431043133315704333104310a310605043133313031310704013104313405063104313031331004310504333136311531463104312e0b310431333130313e31343105310431043106310531833145314c310431333131043106040731053105316a31043107043031423183313331043134313031050a310f31043133313331043130313a310633310431063105040505013107310404315f310f31053105310931043134310a31203101310431043137310d31053104053130313631343104313331393136076104330504310e313631043133313407313331343104310431053133313031053104310a3130313831333155310431310731373133316131303107313b31043130060405010406040831053133310404311331223130310a31053104310131053135312a3104310431063140310131040931053133310431043106310531453130040b3104311105173104313431333031303105310431043130310a31333106050431333135310931303105310431050631043130313331333137313d31040c04173104310831133104310a3133313133045f31043105310531343130310605043134040831333133315f3104313c013104313531333133313a313431353104313931063105310531013104315f31310431333138310131433135313331010405311631243138310431333134312a0531303104313431063133313e310931343104050604333133310b3135310431060505043106310a04013133313731043133042131043105310531043134315f33310a3130310431043145315f3137310504093104313031203104310b31343131363105313331353142313631053134310431333199313431063105313331373531333109310a31363135313331423104433105313331043104313d31053135393105310431373134310431053130310431333106310a310931053133311d313104314331053110313d3137313a3133055b3104311331333133315f3146313a043134310131333133313931383105313031393105310431043110313531333131333135313e31363138310131013127323155310e0505310531063117315b310d13313305073149091d3105313231073105050631013132073231330526310105310831323138310731323106314331063107313031323132050531333153313106310a310531320532313e31253133310f310531333108313431373105313209310531333106311c313031323130310762060a31050506055f3132313e3133073137310531323132310731343133313005053133313031613106310531323105073132313431333133310631443132313231373111310531053138313231010a31323107310531053142313f3132310631083132313331333132313b310531310531013132313c3130313231013107051d0a32312e31330c0731013134313232310c311431333106313631323105310631013105313231323130311d31333131333101310d313231323112313a31383105051231323134310631323107313605310631013132313231333137315931333132310931053105313431363132313140313231473137315f31343133313205313031063137313031323119310f31063431053132313e3101313231053167313231333117310d3130313731323142093132315931343106310531333132311331053133314d31073136313231343131323138313031333133313f313231343109311a310531323132310a31113133153106313231423143313231613133310805053132310631153108310531373105303134313231333133313231083105310b314d3105313a0508311f313231332031323105310f310931353130313231323130310931333133315731323105313105316231303137310131333132315f3133313c313431323132313a3101311c063126313231053105313231623135313105053231013130316131333140313205310a31173101310831333132310631333134315f31323105313c31353149313161313331613132313231053133315f310931053132311431353132310531063431053133313231323137310531013101313231013130313031053133313231313931323105313531013101313431320935313305613132313231053133310634313331063130310d31323133310131053137316131013114313331323130313132310531333161310b313d3132313706343132310531380567311b310a31323231363105313b3101315631323133313b3105313331323132313d31053153313136314031093132313231363125310538310631053101315d310d313d31323131333132318331373105315331353132053031013132313331333132313631053431413106313231323119311531053133313031323105310531323106313731316131333132310e313431323133310a3132313c31063143310131333132310f05313231623146310931333112313205
  | 83 => 0x31043004048e04313131070505203131310405040430043105310c0106013131060831310631345f044204313131100409123131313106450434313131310f0431050861381b313109044e04040531310b310705050631313131010404483131050431310431044930093131313106013404313131310417052531313131330104070431080405043e11313105310a01043004310631340405553131313133090a070f09833031313131050404303131313152010a3331313131070404383131100531313131143304503131313134370f83313131311255043331313131063304310446300431313131083333343131043104380e04313131311734010631313a303105053130300604313104310433059531313131053607043131313104303104050404303131053142010c34313131311e04045f3131313133343606313104060431313116045b913131313101090405043131310133343031313131071f31315f330507313131310104045331310531344b060b313131312b333330313106313405050a313104050430010431310531060a0111313104310433053431310434043131310a040509313131313338040631313131363401853131313139360704300404053131313106013a01313131310104040731313131373a36333131070131313131305d04333131313130330537313131313328043b313131313b043106933411053131043104132704313131050b0630413131043104353433313104130431053138040a05313131318d33040d31313131330401303131313130453104050404603131053101064d30313131045f04043431313131050b08013131533c313131311750043031313131343a01053131313130330437313131313d040c1731313105503513043131043104013405313131310c33080431313131043c31044a0404613131313122343006313105310904040831313131303333013131043704313131010405013131313133430401313131310838063b313131313408313134350633313131313a04043531313131390f0937313131310a04043331313004310404310406340b05313131374a100431310431040106603131313134010605346006353131043104306433313131310633051d31313131040130343131050931313131052120043131313104240a06313131310134050431313131333731310904045f313131313301385f313131311704043331313131353f0136313104310459340431313131053c360131310431041f06333131313138300d5131313505313131313e333a04313131310406363431313131520c0933313131313a330531381a0f30313131310433330431313131335f013031313131363d395d3131043b31313131350437343131313101350435313131313e361206313131310101323005313107083205063131313105343225313131310c321c140531313107060d3130065005313109315d32322531310a0501080b4f313131313432323331310607310505310a013205313131310132050f31313131053009343131313101323131050c3032313105313a30173c3131313132340c3231313131330e460b313107060532320631310531610f2d09313131310932320731313131052534013131070131313131013a320731313131083206053131313134333242313131314432313137050510313131310132323031310531013b0934313131313032323e31310a323131313132480538313131313340013231313131323c085f313131310609050a615c090e05310c313205053231311131050930343131053132305f323131320c3131313137320601313131313409325f313131310a323801313131313a3831050632073b31313131011f0133313131310b320509313131315a34303c31310506313131313334320a313131311232613631313131473732013131313133320530313131310506343231313131323d640d313131310d07053231313131324206310732323031313131330707303131313106323233313131313701303431311305313131314732073031313131300132063131313130323b3331313131013331313f3c3e4d313131313d32323c313131313307345f313131313f32323b3131080506313131060515083131313132150d2e313105313c3a3005313131313233053130323206313131310e33050c313131310532320d3131313135013401313132303131313109323c643131313151010620313131313432014c31313131656a31310b3d013f313131313b3232333131313153333334313131310132323f3131310553080e343131313132680132313131313a33050631313131320109323131050a3131313133320857313131310635323531313131613233483131313133623131353232213131313133343538313131310a3232333131313109373c3b31310133313131313a33325f3131313138323a09313131310135323331313131343209310c3535053131313109343c353131313132613732313131310e063833313130093131313130063432313131313233053031313131335f063231313131323706310510060f3131053132360932313131310630473531313131323e53323131323431313131583201353131313137123233313131310c3201193131313101013006313131313234350d313131310a100105313131313233341231313131365f3131123305403131313132303d323131313134353530313131313233333231313b36313131313083053231313131323935343131313101430c323131313132103131463232333131313134144701313131313032320131313131060148333168
  | 84 => 0x330a04300604301761050430070405010631080431310431093131310531313107070431050431310f31043131313131070709045f56043005063004081c04423704050b040508010b0406050425010b05310431313131313131313131313131310431310431313131313131313131313009040105040c013c08330734331401040807313131313104053131313131310a04070604370c33100408300434855f04140a0105281204040705302033500406313131313131313131313131313131103105313131313131313131313131310461433008303404043316406c3033370805010430343337390106040707043304313131313131313131313131313131310431050431313105043131043131315f050418200405370f360430010409331004010104060933150406460401070731313131313131313131313131313131043106310531313104313131313131315f0416330461133405043617043d63010411010b52091404040501340110330431313131313131313131313131313131060e01045f140401053727043601044a043131313131313104313131313131310a3131313131313131313131313131310409053638333438041730330c390a360706041505042801470c042948333d343131313131313131313131313131313105313131313131313131313131313131010109040114043334303804333b0424300d06040549040a300c0504060504090431313131313131043131313131313105313131313131313131313131313131040812300601303304650b010508304538050406560405083044043010040e333131313105313131313131313131313106310431313131313131313131313131050a08043a34043a353334370b3d33010c0431310431313131040531043131311b0904331f040a3a0501043401040d3005040630040184190d043a5f0401333c3131313131313131313131313131313104053131313131310431313131313131060409300435470c0f043335043334160408053437333004045f403317343d04313131313131313131313131313131313131043106043131313104310531313106470504370504350c01553383370430521e04050c045f4a0549043035344b0d31313131313131313131313131313131050431310431313131313131313131313b06045a01044033014204363304373443040154041c340111043358043338373131313131313131313131313131313104363013120901330430423d053635353131313131313131313131313131313104313131313131313131313131313131063335350430330136041a37043a34330501360451840430303323043a46333a313131313131313131313131313131313131313131313131313131313131313104343e33302f353533384201620c6004310531310e31053131313131313131310d1d153e05325b3a0a37050a17324230380b053832050f3406320a05320b01010531313131313131313131313131313106310705313131310531313131313131640507070c06050c1b32063e32010133155537013830083207060c3705120a3231313131313131313131313131313131070506323038054e16010c32063e323307313131053131313131313131313131313105313131313131313131313131310542381c060130323233085f304433323001090507320f3b050132383732102a31313131313131313131313131313131313131313131313131313131313131313a46333208333240610a34323b09326505300a06134a0732110561013006053231313131313131313131313131313131063131310531313131313131313131312f320133323401300532346a323a0d381f3005325f0532132e0130323a1432360531313131313131313131313131313131313131313131313131313131313131323c5f5f335f42323262333430333d3205313131313131313131313131313131060f22323642323301013732330c32070c0107340532393d0124323736325f42313131313131313131313131313131313131313131313131313131313131313105343230143246231233323f303233340a32405d3230330709323c1c321114333131313131313131313131313131313108310531310531310d31313131313131050e06323809323801050132065f32303c05320116320515100a323001320d3331313131313131313131313131313131313131313131313106313131313131313535053401320930536132333032680917320133065130080532433a320a0112313131313131313131313131313131313230050f1d051c32081006330d402f32053131313131313131313131313131313131313131313131313131313131313101323409320135350a32330832330c01393711323012323309353032335f320131313131313131313131313131313131313131313131313131313131313131313233013401383332320130010a343732090a2644050c173664320534323356013131313131313131053131313131313105313131313131313131313131313131010d323442323733015b323d3332363706053037650a3332326109010b2c34323131313131313131313131313131313131313131313131313131313131313131053235353237340165323a363227330131313131053131313131313131313131320e74330136093205303a533535433205350a3230013209373339321436320131313131313131313131313131313131313131313131313131313131313131314f4d30323340320a4134333255333267060c323035320a39300132333932340131313131313131313131313131313101
  | 85 => 0x310a330404313830040531313d33313131310a0531040433050404313314313107073104040631310431053005313304333c31310704313131310429313109053104043005313330300831311b04313109311104043161050401313105083131480404310b33313131315f30313104300537313104093131313134333131300404080c310707313108050804043106308304043111053131053133343131040d0431395231310704300c313104013131313104083131050108333131300431311037053105043131313104053131383304333131011231313131050431313337313106333131043833043131430931310431330a313139341805313104333131360404053f0531310531331431310434063005310441313104315f0531310b3310040483313105155a33313130043131313115330431183404073131210f31310433313106373131313105043131330933043131640e313131310e3d3131040504313334313101040105313104333131313104053131383305303131333a31310631840531310433050431313336313104310509053133043a473131043431310a253131200431313131043631313c340405313157333131313130393131053607316104043157050406313105303131313137013131043e39333131380f31310501313104363131313115333131360438343131373831313131333b3131092a310d3038060404051104043105123131040608843131050427063131045f313105593131330431313131043331314701043a31310605313105313304313115453105610404310b3f040131313034313105313346313104414304313101333131061c0531040c313104312d0531313d3309333131303431313131043d313133830c040431170c31310a3105080531043f133731310409313104315f0931310a040504040131313837350531310633313131310a0431315c33043431313335313104053131013331313131160431310501050431313313313131313733313134680431053931313304084d3131043431313131046431316005303e31313704313133093104042e053104310a0b31310104300531310b0431313131043731313409313111040431403304093131333431313131053631313301110431315337313105040431093b31313131063331310435203531310405313131313301313137343131041031310b3d0a1f313105043131313134353131363f043331315c423131043101013131050430333131043731313131043331316030330e31313e043131045c313101053131313133043131300109043131054331313131133a3131343305313335313104340f0431315833313131310105313135330538313133013131303331313a0431313131343e3131333633303131101531313131010431316b054f0531065f0c31313131320607310549055c3131061031313105303231314230310b051a05310601383231311405313107315f0631313732610a313105433131060a3105070531310531330f313130323065053105323131313132053131783331310f32313105343233313101583131313130333131320933323131300831310705323306310a08335f313106323131053133323131011c32053131093331313c080531054b313131310805313132333033313132083131313105443131333231311e0531310132051d31313234313131310513313133610c3f31313d323131060131310837313131310f3231311b3c2b3231311b33313131313b853131320105311d320a311810090531310e3331310c3107053131323305323131334a313106333131326b3131063105613131333233013131363231313131323a31311d383131055005313337070731315f32313131310632313130053237313105073131010531313a333131313107473131323705933131320131313131303331313d32054231313301313131310c323131013e5f3231310a053131313133013131320131314530313141320159313132343131313132373131050901333131173231311338313105323131313132053131073307333131433d31313131053231313334313109333131321033323131394231313131333f31313732410531313233313108300531050a3131313101053131353315323131081131313131050b3131323031050b333131013233063131323031310531323531313e145c05313130323131330c31313b32313131313230313134373205313130333131313130323131051731310a053131323305323131330131313131055f31313332612c313132353131313105320531335f0e1a313153053131313130373131323401323131056b3131300531313233313131313008313105320530313133323131313132333131010831313234313105010a33313135323131313101323131376b32013131348331313732313109053131313133013131323535353131323a313131312334313137320931010631313205303231310530313131310a30313105324e3331313201313105353131333231313131323331313413323031313535313131313332313136370631373231310953065231313a3b313105313330313132010932313142333131303f31310512313131313705313109320633313130323131313132683131330138323131063531313131051a313132373306313132303131313135353131433205313234313135353d053131103231313131093231315f333214313133613131320531315533313131315f32313138010532313133513131313155333131320a313105293131333234013131324631313131320a313101053f0131310532315f
  | 86 => 0x310a4d040604040831050e0407040420063009311e4e3131091631310507313107073104050404310f090531010431310731080531313a0405310a0d313107043104043a040530300b04040504315f30050631313a043131370531314604313134040431040731311d043131040f3131313134043131045f313133043131045f04080c31302e3131040531313d0831310a040434043109333131042b3131830904315f30053114090431053031310a300604313104373131050431310401313110470531340531310f0631311e5f3131043143303131343f04312d4031313337313106393131333731313430313108330406313105093131043431310733313130040405041e31310504043104013131310507043131043731310c04313104331004043004310c333131044604313d300b063131383331312a3431310b0431310401313105343131040b3131063331313131043304310734053104683131060104315f063131300104310f34313133840a0431310448313123043131333a313106318405313106040531070731313404040531310f06313104183131303431310a253131340131310106313105013131043105363131343831311f33313101360731300405310406313105043131043407073131013931310515313138303131050131310a343131013331310604313131310707313130333131380131310604310d345f05310104313105010631400404343131220f31310401313130013131058331312a3531315a053131290a313104310908313130330431300931313045310535043131044431310604313104333b0b3131051d31314006313101333131061c0531300431313412313101043131053106303131303a31313437313133040c040431040d31313004043104333131313130333131043a0531503431310412050404300431085f313104013131333c423431310f043131063a313133353131040531310630313104093131346031313131043031310608313133353131340104310534313124433131063331313d0805043131043c313143333131370131313009310406040431100d313105043131063105303131063531310d3331313404313111043131044a05310604313104095f05313134013131410631315337313105040431040631310a04313104343131313124043131043331313e3631313734313104103131340a3131330631313837300b313109343131333531310642313104310101313101330431123d313135353504313104333131360431310406313104303131061031310438313134303131313104353131331c313104373131343305313601313113043131300a3131333a045f3131353531310439313133013131303a313133063131105f31310133313131313e33313135353131420931311b01320531060e380531321031315f2131310d31133e053107070a3105013131180d3131051a31053d3406313a053131060105323131320131310105313132063131060a310530113131050131313053313131050630313105303131343e3131783331310f1f3131123231313c373131473209013131303331313207313130303131070534323131054e31316532313132330707313105083131061231314933313144080531010531313943313109323131053107073131273231315d0c31313332313132053131113b0531323831315a5f0a05313107323131010631313d323131063231313239313134323131320131313131333231313240313134323131320105311d0e31312e32110506623131053232303131143f313132063131054a313106013131050d31310a0c3131073331313131063331310d1e3131340131315f38313105323131320131310732313132360510313101343131303331310659313147053131093231313e3431310a32313131315f06313142323131333431313d3205323131061f31314a053131320a31310631303231313233313137323131325f313132343131393d3131323731316742090131313432313105063131613231311342313130333131323631313034313131313230313146063131323f313133343131095d3131330131313c06313101333732313132343131013231313233313108320531320531310d32313108373131053134323131323831310e323131323031050b0c313105063131323031310b3320383131053231313535313126323131320c31310946313106083131050931313131053431314516313132333131010131310a33313130013131433a31315f01063231313238313134323131323531313131050a31314b3231310833313161320506313135353131323331313a733131340531315f383131123c31315f4931313131340131313535313133013131090131310932313132333131303231313265375f3131063331310137313134013131013431313e323131053931316432313131311a343131333231310601313137320931010605316136313105343131560130323131065a313105323131325f31310534313130403131063331316411313131313234313137333131323d313136370631303731313332313101623131343232353131050631313256313142333131422b3131343331314d0631313b533131313135353131340131313a363131330930363131053231314c01313106323131313101333131303231313a53313143320531613231313268313139323131320f1c303131063a3131360a31313328313138053131323031313532313132373131313130323131326831313332313132063131322931310639313132333131340133013131623231310133313101323101
  | 87 => 0x3104063104380605313131040520040806081e040631043104012105313131310704050104053131500706043131313107313131053704450431313106041742310504315f1b0104090405310405452e05043001043131313e095404313131313d0b04053131313105040c07313131313131313104333030313131310f09330104073724080431314311040e053131310a0704315f3005043131313104303401043105315504060c313131310830330406380409313131311a3307013131313110054d04313131310401055f31313131043131315f043a333131313133403037313131313829045531313131180409330401053831313131370a0434313131314230040a0531313106043861043131313104313104834e34053131310c300433103104310130050431313131044601300b0483303131313130303334313131310406058331313131943b04093131313131313131050737043131313104013d01043131310104853331313131053407040a0f044b31313131070430333131313106313131050a045f043131313704834a04830f333131313105090438313131310a20010431313131045f0d3331313131043131310c04363431313131303339360704053104050709313131313601333407370104313131310433013e3131313105040a3031313131540f373a3131313131313131933733123131313130043b013106050411050437043131312704053004132230053131310a0504013131313105302a043131313104065f3531313131043131310804335f313131312f080d453104313104300e080531313144300433684605043131313104370a413131313106045f3e043131310944050431313131053131313c3804333131313133373d010c1704083131313113040a3404313131310431310461303f313131315f3404300531043149062e333131313104015f3c56040f3731313131010c303331313131043e060531313131054f045f31313131313131310633380431313131043533080431313108040c383131313161333404053004013131313134041f09313131313004063a043105315a0b30043131313106053131063504300431313130333713310431310401010131313131113034013f0a4533313131310430361b31313131050904303131313120040b373131313131313131045f33353131313142360434313131310a33013431313131045833375204093d313131311a33353f31313131043131314304052431313131013d36353505042e3131313130043330313131310401060a313131310933041d3131313131313131344352043131313104373a33053131310f460433313131313304463a04413534313131313d3b043331313131373a3304313131310410363d313131313131313133353e36313131313822010430300e05310731310506174c313131310d31053132050649093131313725050a310531315f14083207310531320507080508300d31313131070c06323131313106073e01053131313005323831313131313131316445303205313131323e20333131313101320510313131310637013209053234313131311c32330131313131070631055f06074a053131312d323e330701050131313131610732a03131313130050132313131313206051331313131053131310d32343331313131330144323131313105374201313131310c38322f0a3907323131313105300107313131310632303b31313131381b303231313131313131313e07323c3131313130320a01050a3131093230050c313131055f0632300c32073131313106323033313131310601053031313131303032303131313131313131051201323131313132013a3831053131075f3234313131310132613605065037313131312c0a324031313131013a0932313131310514103431313131313131314032473731313131013433320532063831313131560a193231313131063131310630323e31313131073201013131313132334f0731313131303732420907303231313131323337833131313113053230313131310732330a313131313131313132381c3331313131333f323431313131250130323131313132301b333832330731313131015b3f3231313131080530063131313115080532313131310531313130063233313131310532100931313131322b3c3a05313131013032332001053231313131323435013131313130610935313131314a3225333131313131313131325f1537313131310833322231313131053c343231313131323a010106325333313131313338623231313131310531310e3230303131313101334032050a320131313131083237343131313132463a33313131310538320f313131313131313109330132313131313201330a313131310a55321831313131353265013233340a31313131303032013131313101353c32313131313233303731313131313131313932083531313131010134320931053135051c32313131313234336261320636313131310d33303231313131053632013131313114320943313131313131313132093301313131315b3d3237063131310632353831313131090a01320c5f3253313131310132130b313131313205370b31313131063b323e313131313131313136405f3231313131323601013e06053231313131320d0130313131313131313105320137313131313053353205313131011032333131313133323601323834353131313101363233313131313a32393331313131053e343231313131313131311d333201313131313432330931313131323c0143313131310f3332013301303231313131323a122d3131315f
  | 88 => 0x3304063a68303d045a040705050911040608310404313131093105310431313107040531313131310f04313131313131070934040405121005370804040a094293050408090405300b06043808040f3005043131313131313131313131313131313104310531313131313131313131313704050c3b8330045133061415013304040731313131043104313131053131310a07040c39040633100804303f043401040a05122f270401040534300607330a063131313131313131313131313131311005313104313131313131313131313104550806010c043f04163a3333400437083a8333043934373806070404303033043131313131313131313131313131313131043106043131053104310731313134042005050a30040f044e3407060c33103604090d043433150604070104943031313131313131313131313131313131040605313131313104313131313131314216041319330e34053004300b040785045b37340706040104420133053404843131313131313131313131313131313106015f040405010a052701040401834a043131310531313104313131313131310a31313104313131313131313131313104053d0639363338043036343033393607040536340713040104300c36093334313131313131313131313131313131310531313131313131313131313131313152093004041530330637330404223b1c30060504045f490d300506040417053004313131313131310431313131313131053131310431313131313131043131310434063037300433040b05010601044535043705053406043004100e440c34333131053104313131313131313131313106043131313131313131313131313131050801040409343a3c380b3333373d010c3104313131313131050431313131311b041f34350555040504013f0134060405060435110485080d3404330504013c31313131313131313131313131313131043131310531313104313131313131310609045751043530343304064335335f0405109122343343040c173819333401313131313131313131313131313131313104063131313131310405313131313106053504043005350c353e040433373060040c4e0a050604050409122130340431313131313131313131313131313131053104313131313131313131313131318304013a345a4e333604333542360134343504060c040a09113304343004333731313131313131313131313131313131043812010c5f043304600530013d04353131313131313131313131313131313104313131313131313131313131313131065f043333351701344304063d373a3305013404046101305b4630333318463a3131313131313131313131313131313131313131313131313131313131313131043635013433043533353e363801045f31310e050506313131313131313131310d150540093e323a0a053449065f05308305303207180534060a013232053001053131313131313131313131313131310607313131053131053131313131313130070c05053034301b060a32323e083315323408060907320732050a34375f32313131313131313131313131313131310706320505073817160c064a5f323e3307310531313131313131313131313131310531313131313131313131313131310532063a4201013215323433330144323209070f8d0532070507421030383219313131313131313131313131313131313131313131313131313131313131313114333248463233403e06323c30320701050a13070c34063211323005050f343231313131313131313131313131313131063105313131313131313131313131312f383732323334300506073232013a381f0532060132050e2e6132347b3229360531313131313131313131313131313131313131313131313131313131313131223233343c061c32403247370a34333205313131313131313131313131313131062232010e3242333430323e103201240c0705385f34323d32334f300a3732423131313131313131313131313131313131313131313131313131313131313131053a143d3430320632383033333f32340a594732325d3001095f303232060a333131313131313131313131313131313108053131313105310d313131313131310506324230320838013432330532170c3235160505103206104d3c3a190f32333131313131313131313131313131313131313131313131310631313131313131320543090a343230320f30372d33326f173406323233515f053c3432323a01013131313131313131313131313131313130051d1c0a09053208320d2f14334032053131313131313131313131313131313131313131313131313131313131313101063332325f09350a330632326433613e11323437320833095532683532065f313131313131313131313131313131313131313131313131313131313131313101323a333334383239320a350f0c3432092605323206353635055f32323433013131313131313131313131313131313105313131313131313131313131313131324b304c54343233323033015b3d3237063289330537303234323538010110323131313131313131313131313131313131313131313131313131313131313131050a583232353719364009323236620a313131313131313131313131313131310a320109153336320532833730533532050a323435320161015f32333332360a3131313131313131313131313131313131313131313131313131313131313131403532010632406101333201343233063233300a14113239323c21435f3332243131313131313131313131313131310f
  | 89 => 0x3105300c06070b310431040506043104060431041e313133060a3731040504310731310f05053101043304313104053107043331313406310531310a043131423133083104060431300431040131310705053107543131340406043131334c31953105050431315f3104063131483331310101313105373104313101303131040405040634043104080905313133a1310a600f31040e0431343131040531310104070431050440313331310f06313105063131330431311331044a313138343110043104423131053145333131340431040504313104303130313105333131373104053131335f315f31310704313133043131010531313431330c3131013c31603131330431040705043031310b06313134053131330a31043131099a313133101307310406043138313104053131250b3131305f31313404060431310407310431042205313104313316313141053131123331043004310531310434313101040504313104073101313134333131110a31313704313133310436313105133106043331314d34310531315f0431314a043104053331310431363431310633310a04310401313133315340313134043104330431310405310c313133013131360706943105051c310431316007313134073131333731313e31053731315f04310531310a0a31313a312404313133503131043f31313b3331303131063431315f3104380405050831113131300431310504310406223131040505303131093d31050431042a313135310d053131330431040c043131043331083131010531314531300531313319310431310e0e31313368043104053131413133353131340431063131445831310504010431310434310504343131374f315c313137333131090c06311004310434310430313135053131353331313a373104313134303131040505093104010431353131043331313c0131310634313133310a043131043731043104050631310431923831314a3331311e593131350431333131353731310504330431310405313431313335313101053131120431315f31040531313306315f3131180631313304010431050435310604353131300531063131330431313031383331310101310431312a54313104303131043331310131303e31313433310505313a04313137310405313133303131060931310b3331043131360531313431340631310504313331310430313137363131330931313f3105043131360131040e04313104333142313106053131353331313504313105310433313140013104313133063131043105353131515f31318d053131333431063131370131313305043e31313406310f3131053331313a0431313b4b3131333134063131054b315f3131040531313d31333431315d353131063331310455310531310141313125773105050e31314c31370831310932310d30323105050131333131010631310531323c31311205315f313133323131640505314d3f3131323107053131330d31063131333a313109050532313132343131320531313308313831313e323131333107083131343331323131370531313209313132303131053134333131073231070805053133323138313132073131330731310605313101313332313132053133313134323131053132333131673731050578313109303132313105333131323110323131325f31053131383731315f0a313105323131293132073131343331063131685f313132313047313105343131333431310632313f3131325f31315f0505303131300f3109310505333131323031313214313133310f52313105323106313101053131303133323131320531313233313106563105313107323131383133063131550531073131324e3131360531311501313140310c323131323731373131053231313431320931313c3331316130313105493132313134013131320505310e06313132310105313133073106300731310a323106313132053131143130323131320c31333131373d313142093131333231310a3132773131340631133131323d313105310733313106323131053231313207314031313f333131343132053131334a3125313130323131333231315b0531313231333031313b0531083106303031050531340631310830310505303131013231303131323331310631060531313208316a31313068313133203131340531310131324f3131280531373131320931313331100931310532313133323131320531343131333e31315f3132333131080a310531313a323131010631310533313132315b1231313f333131333431310605310e3131336131313205313132173131343106053131333231303131053331310131343231313233313132353131053031333131013231310531013031313832310a3131320531315f3331313006313105313a323131320131013131333231313731320a31313b01313130053131333531323131014031313209320c31050536313331313432313105323131330631313231055f31313001310531313234313143313a05313133323131613231313233313431313d35313137060905313133343106313101303131320c3131320531310e31333431313732313331313b3531313e31093231313245313132063131623c315d3131363231310a3731315f0531310631320931310a0531312a33313154423105313153343131320505013131303231373131323331310a1c313136063131333130323131321731323131053331313231404b313130333131583831313432313331313236313105313332313132343136313133013131230531313a323131013132343131332667
  | 90 => 0x310a041a060461053131060431310407063005041e010431040531312101313107070405050431313a3405310608313107313404313104450431300a3131300431040901040511380931040505315f30050604315f043131430a3131550131313004313104073131054131310c0431313131043331310630313133043131040a04080631302e313130043131043431310a0405010431340631310430313115610431010505310804313105073131500a06043131045f31311a38313107333131108e31313005313104303131050a31310431100131313833313130403131333731313004313104550431340631310733040631310509313144043131043831313a043131041e053106900431010431313105040d31313734053101043131043310040518043107073131040631313d300b060431833331313e303131053e313104513131053d313134043131043a31313104062e0431330b3131045f3131011d0431010c3131413331312034313133830a043131040131310733313130363131063109043131045f0431265f31313404040531310f06313105043131040131310a25053101013131040531310d0131310431303031313c3431310c33313101360731043305310193313105043131043407073131013431310409313130333131050131310a043131340631311519313131313337313136013131381e31311404310d120405310413040605083131120404300631220f31310a04313104333131053e31312a343131044931313038313104310509313147043131061b31310a453105040a313134060531290431310433350b3131051d3131040131310a3b3131061c04313b043131093a31310543313105315f043131043331313437313133040c043131040d3131133504310a043131313104013131053f313150343131043005043034043106333131045f3131333c013731310f04313157333131383431310405313106613131050431310435313131310a3331310129313133353131340604310194313134383131403331313d5f0504313104013131060a31313e4431313009043106043131300531314701313106313504313104300431553331313404313104303131050631313604313104015f0531313a38313104303131373031310504313104063131203731310b0431313131045f3131353531313e363131373431313a333131013431313358313138375f0b31310904313134413131013331310431055f31315f043131423d3131353501043131043331313a343131330431310434313106373131090431310433313131313d4331311b0c31310437313134330531340431310433313109013131333a048331314a30313123333131340631314516313133353131043031314654313131313535313133363131420c31310118320508310e34313105323131170131310d3109050531554909310501313108303131060931050232073108050531010105323131323f31310707313106323131060a313137110531323e31311305313131051e45313130320531340631310133313105323131320a3131073731310c3209383131303331311c32313132063131070532343131064a0531113231313233070731310508313132013131093431315f08313101053131615431310509313105310a32313132333131060131313332313107073131050631313238313108090a05313107323131056531310101313106323131323831313b333131413231313131320131310a3c313134323131320105313a32313109050c311c0131310532323005311430313106053131320f313106013131050d313132013131373c3131313130613131333231313406313107383131321e31310c3431310132313132360510313101303131320631310c3831313405313109323131055f3131383d313131315f32313132373131333431313d3205323131061f31314114313119323131063105303131073e3131373231313206313101333131340631313237313101420930313136323131063031310f333131130131313433313107323131323b313105310938313101333131323f31313334313138093131303231313c30313101333c323131323031313406313130323131083231313205313115013131053231310531323431310633313128323131320831055f4d31310a3a05313208313130332030313105323131095f3131303a3131320c053109453131350531313234313131315f163131343731313233313101013131083c313133323131063a31315f680632313132303131330b31313032313131310c32313132303131343331310132050631311738313108323131323031313005313135353131055131313406313131313533313106323131330131310168313105093131306131311e3231313208013431310633313132613131333f3131010a31313a3231313d37313101333131313161323131323531310801313137320931210505312b32313105343131060b42323131063a31310d3631313532313105213131615f313114323131323431313131050d313134063131323d31313637063137323131323805311561313134323209313105063131013231313201313135353131113331313230313133013131313101403131163231313a363131330a30013131053231313406313136303131313106323131323731313a53313143320531325f31313033313139323131320a1c34313106363131323331311565313101053131325f313105343131373231313131323331313818313133323131320131313b3c313101433131323331313406333a3131343231310950313135353101
  | 91 => 0x300a31040405243a30450a050504043030050e0404310133050d3131063104120631093306040431040533300b4e3131093138093d0431310431063333013131070730040433053131310133330431310f310504043031313131300a3004313107073131053104010433053131313a0405063131313104450401313131311004300404313131060509933131043105300b040431053101380806313104310105050618040405313131311a0505043131310533040401313105315f34070431313104040a833b3131053106040405313131040433333e313131313304040931313309313104310549010631313131045f3833313131310805333031313131040704080c0808053131310404050501313104053330060e3131050404010c0531310a040431313101595f053131043107331004043131310530300131313131831004143131313105042f040431313108010407053131311504060431313131053006040405053831313131050404373131053104013705313131313404042a313110310501090404310431070706333131313111050504313104310520112b313104303131313133044c0431313131343f04053131313138330504313131313337080531313131043304013131313133373001313131310455040531313131303304310a463a33313131310433332e31313131053843013131313139340133313131040405050931310631050404303131050404373005313107310104043031313005070404313a3305463131313104370f3d313104310a34070531313131043310040431313106010d0531310431493315040431313105360106313131313d180b3105040406313131313e010733313131310104040c313131310534010431310431143012330531310404330a063131043105010c17313131310401373331313704043105311530193331313131563405043131313133300b4231313131250e0411313131313304070431313131300104053131313141330504313131313310313104333342313131313304044831313131044b0733313131313833333a3131060e31050504043d0433053131312504053031313131040104093131313134040405063a070731310531043e0d053131043107333336313131313338093431310a3123333304313104313330060c31313131160c0a3331313131373333073131043331313131070433043131313134380448313131313c3457333131313101360706313104310536154c31313131040a013331313131010533193131313104343131090505043131313105151c39313131315746450431313131303e053031310531070404053131313127050534313131313304043031313131113a1a043131393031313131045d040531313131303333363131313136090438313131312b04330d31311104040f0406313131311004300c053131040405040f31313131050404310d05053031310a0404065213313104311d3006053131313104050501313105310a068304043104315f05053531313105333801043131043135350105313104083131313108040104313131313033043d31313131050406043131313115454d05310404310c330501313131310444303031310431062e480531313131043331311c490a04313104310933330b31313131053f30043131313130413033313106310504040b3131313130090133313131310904043531313131053030043131050a313131313350043531313131093a160531313131043304343131313133040c0404010a0605313131380404143131310404353a38313131310804043331311b09313104313034013331313131043a050131313131333f010d31313131040a050404313131333511063131313101080d04313131313033053d31313131333c31313733040931313131333401043131313138040433313131315c3333353131040533092e013131053104303005313104310a333301313131313301340c3131060431313131055749383131313147300f33313131318305336131313131340104333131313108043304313131310543043a3131313134383533313131313d05313104354a05313131310c04343c3131313133011034313131312c04370531313109570404103131310533011c04313110319b040433313131314433060431310633053131310405040a3131313105350c0131313131041d0433313131313404301e313104310b4e0a33313131310405053531313131330a213831313131040f3131335f0104313131312b303405313131314033333431313131330d533731310504040138053131313135040409313131310423091031313131480404343131300631313131303a0105313131310433333b3131313135353a3031313131373433043131313105010c3c3131313134011133313131312734335f31313131383731310104043631313131050a3034313131310f3d040531313131363f0542313104373131313101040c04313131310a330430313131310504010431313131353531310412375f313131310904043331313131040505373131313105040430313104312e05053731313131043c273031310431095f1105313131310405342531310604313131313633055f3131313133180104313131310a013805313131313433050131313131333804303131313130043005313131310433043631313131333a04310c3333233131313133533535313131315c34583331313131353333013131313106305f33313131313033330131313131051c5604313131310f3d01333131043431313131280430333131313135350401313131313336200431313131200631053306628531310531322430053131313101333354313131053208080d31310d1d313131310540090b313131315b3a0a32053131311a050609313131310530320b053131313005070731313131053406013131053111322e32313131313005053132170a053131313138320530313131313230070731313131373232053131060a0105053231313131053e012f3131053108015f05313131310605050c313132053131313106320532313131313307323e313131310e323d3231313131093315303131313132080605313131310932070631313131323032013131313147323131050901303131313132300133313131310a3405583131313132011e1531310705313131316633050631313131324e163a31313131104a30053131313132330731121e0932313131310c33333031310631050a06323131313101a40e3331313131053208093131313114303032313131310a3205303131313105101d323131054a31313131323a32383131313130321505313131313233050731313131333257323131053109307733313131313d050532313131313309373031313131070731313332323a313105313051063231313131303232343131313133013d32313106313233064c313131313332323931313131323b01333131313134323265313114333131313134053330313131313240303731313131303c303331313131320505303131090532090c363131053136321105313131310633053731313131333231315d33330d313106310707063f3131313136010133313131313233334a313106314f5c0632313131310f33333e31313131053049323131313106306433313132373131053106320132313131310a05055f3131313133323632313131310c381f33053107310b0533013131313132232e01313105313034523331313131323605310a3d0705313131313f0505343131313133375f32313131312a400c05313131053332320631310531365f5b323131313138323212313131313334073231313301313131313234324f3131313142323a333131313132373201313131313d3205310a1337053131313109320507313131313238013731310531073232053131060f3131313101010e05313131313233330131313131053e100a3131313132010c32313131310538306631313131393d0132313131313405333c31313131054231313032053031313131059b34323131313141323234313131313005053231313131051f013031313131323d2a33313131313605050731313131320117343131053231313131333d07073131313146011232313131310e33053d3131313133340a05313131313032053231313131331b32383131313107323632313131312c333131323c463331313131073232343131313132303942313131313732323331310831050b1c0d313115310632323331310d313205050131313131053232373131050e31313131334230063131313132380105313131313533050c31313131321a3005313131311533053031313131330f103231313131303a190531313131303331315f32323331313131303333323131313105323230313131313e01303231313131383333353131313132340146313106313535063331313131323333113131013205313131370533083131313105303b323131313134372d33313131310105175f3131053135322432313131313005051b31313131333206323131313108293131323d063e313131313032323831313131323333013131313133323235313130330531313106050a17313131310532081031310531320a3233313131311b3205313a0920053131313132050535313131313301160e3131313132343a0531313105335f14323131053106150c05313131310c3333323131313133015f493131320f313131310532373231313131353532333131313101323332313131310528303831313131113435053131313132330930313131310501015f31313131320e31310530273231313131390a093331313131300505323131313137083409313131313932055f3131313105343e323131313161323205313131313a3705323131010531313131323332433131313133323001313131313235323a313131313732090a31313131053245323131313101363233053131310132333231313131050131313205051e31313131053232093131053132360905313131313032320131310531353509053131313132050540313131313301060931313131324372053131013231313131384c3005313131313733333231313131346835353131313136370605313131313233050c3131313133320141313131313238320531313131343231310619013331313131323333303131313105533a3b313131313201423331313131050a0c323131313130363433313131313005053231313131053e3b533131053031313131333225323131313134103205313131310132053231313131330c313136320c33313131311c3333323131313105323268313131313030303231310a0e313131313218323331313131303205353131313132373230313131314332052c3131313133341230313131313265380531313131303305303131313132113131303333323131313133304e3a3131313135350132313131310a3333013131313132305f0a313131311e32320531313131323333573131313133323237313133373131313105013436313131313201553331313131380533513131313132010632313131313e05332f31313131053961323131313114435f33313131313405313134323237313131313905053231313131333232463131313112011032315f
  | 92 => 0x330a310404303131060404313417313130830a05300404315634313104063131063109100804041f31310604043107070405613f31310104313105343131040607075d04043161050504043431313006313101600731040f0631103331315030070731310904313130013131040131310430313105073131123331311004313151040431050b3131040531310834313109443131045f313105043131402d3131050618040431390f313104063131383331311a333131044031312904313133373104040a3131090c0431053031313704053106043131343031310415313108333409313104303131050431310c013131010631318334313160303131043331313104040531050b0604310901313105040631050404310707313104833131344a5f050731041831312004313105363131050131310a0431313a06313104343131100404313936313104063131093331310d0531310437313111043131050131310b310504043130303131043631313c34313147303131043331313039313101360431146006313b330531070731310401313104363131051304314833313107348304043116053131043431311306313119373131040b3131393331313830313104113131010b31313909313114043131070431310633313104553131011031313131049331313337313101333131360431313404313138013131333b31310101340d31310604043105303131040a31310406313130343131013031310d33313104310d05313106043131300e3131333f313104060531503404310c303131010405310a0631310434313130043131303304315f3331310904313134013131333c040831311201313106353131343331313a043131853a3131043431313335313137053131040631315504313105083131050131313a043131064a3131045f3131313135343131043305312c043131185f043109433131333531313733313134120631050404310195313104083131343831313009313104333131123431313d06050a3131080431313c063131043431310449313109333131303e3131370431313109010404310501060404053131603031050e013131043d3131050431313535063905310504313130053131043731310434313136063131050131313e04313130343131040531310c0431315f0c31310a35313105043131063331310430313131314f343131044331313304313109203131363d313160373131063a313134330504045b3131340904313630313110333131303331311206313104463131333a5f063131043431314804313158333131013331310139313134383131331f31315f0431313d39313104463131063031310c3d3131040c3131353531310933313131313733313135353131343e3131333631313338313142013131130431315f0131053006313132340e3105070531300805312e2406310b323131343e313132330d1d3131153731310501313134323131093231313e6131313234313149333131300b053105323131300531313206313107073131184331310537313146323131053139173131083231310c34313132333131323331315d013131304431313332060a0105070510373131064231310510313105010531323831310b3231315a0664053131073231310c0631310534313105013131304231315f3f31313d32313115303131320131310132313108333131060531313432313107073131326531313131053e3131320731314d323131303c313106303131343231313b013131322b053431310a06313113323131070731310c3031314a053131068331313230313131316134313105063131303231315f3e0631070731313732313133013131320906315f3231310d330531324f3131340731310f303131323731313632313101422f5f31313c3231316606313132343131320b31313330313101333131013231311f3205310530313132053131061331310101313132363131053231310e34313105310a32313143383131322031310633313130333131323f3131073231313334313132013131385f3131330631310f323131303231313c303131320f3131613322463131325131310532313139423131344331310632313141013131323331310831050b05313032310511303131320e31310661313134330531014031312732053231310635313132093131531b31313006313132333131083231313a1931313205313101343131160131310532313105323131103c313132353131064931313131320631313533313130013131013231314b323131330131313233313106013131343031310555313113323131301f3131353531311932313133013131322832343131050631313f333131353231310a323131303731313261313134853131173031313732313106303131320831313230313133393131013331315f32313131310f39313161323131330c313132353131325f313109013131103431313732090a313126323131050c313132643131325d313106303131103d313130323131313130333131363231310101313132373131050b31313a5331313535313143320531340b3131320f31315f32313123333131373331313932313111363131320132343131160631313d3f313101323131303231313630313132303131330c3131060531313222313165323131050b313105343131353231313b01313132373131313106193131323331310132313138013131413431313332313155333131325f3131053231313b3c3131320131310143313130013131323331313932313134010501313138323131341031313246313132013131613331313f06313119323114
  | 93 => 0x3130050b045a3a0433310c1704313104310e123104330731053105070431310406090414080431053157043131044e3109310433123131090608043131045f31073131330431060431300f31040521310f0531050431310431333031313033310708043131040f312d3131050531311d050a04313104103133313101013131423104300505400431080407333331310e0b043331063004310731310505313130053105090431310431300731040708313e31310804313133050c0531314c8531340431010b31043305040531313404311d0431060731310531043a313133043131333d3104013331013131070431310431053031313005310931313333313104040c0504070631370407063131153031043131043031313304370531310609310a043031070504310f043106093131333104303131080431303131343e3131050433070431073331043131040631310504052d31051205310431313333313130060431308331313031043431310604310531313a303131383104333131340431100504050504050631330431310433310f31040f373131343105043131040531043f053131303731043131043831313f042d3a3131330c310431310430313137080604313104343105313134423131373134043131040731143131071631313304313133333131343101013131051731043131040531312631330631313c3331330431163731040631040131050f04310504051138310434310433313137043131078531043317310531050104313104310c2431040536311e313130043131331004133131050431070431341d31313331043a313140043152313114383131050b0531050431310431334331313c333133313136043131043105063131850531043131040631310704062231310534310405310405313141043336313115333131043331310604315f3131050531313405040531313404313331313d37313101045f053131010131043131043731310a040f5f313133063104313104073131010a3131103431310531042c3131330431233131333331310631040f3131053a31064004313104013139050405053131010507043131040131063131010a31314a04313104453131330436053131120631043131040631310531064731313334310a310401203131053101043131333031013131333331313431360431313a013104054231313005310431313333313138311f333131846831043131390531313607330631045f3331493131300431310431053431310605310131313333313134073131064431311831050431310405310531313414313107310a3331310430310531313a043131043106333131593431383131360431313331340531315007313107043131043831013131090131313331330431313433312431313b193131053133043106041031300604493804310531050405050405310b31043306313111043108041331313504050631055c0531043105040d31310a0401333131060131050a04064504310c31830431310435310131043460313133053c04313104013104090c3131053e31043131040631313304333831313a3331043131043431314531303a3104330631053105060431310431060131040534313b3131340431313330310433333131063135043131041d313f313105053131343133043131043331060531050431310431333431310633313331313e0431310431054731313405310506043131043431333131343031313a3134043131333e310531313d303131010c040633173104340804103131050431300431050531313531040631314933313137333104300931343131050431313a054705313130063133313106043131040504053131300431093131834831310931041731313304310531310c0631313c0131312304313104313a06313133573106313133333131043101343131373531043131043431313304340531313a3031043131043531310531350c313133013106041e31313433313a3131350c3131053104373131370431063131333331310f040537313137053104313133333131433106333131353431043131340531310105313130393131353104333131013c314431310a0831313331043e313101043158313128040531043109183104333a311031313304313104310a35313105423106050431050405315b31313333313135310d043131045231063131050531313031113331042106313a3131050431310405060531315434313331313404313104303131010a313133315d0431310401313e3131305f3131343101043131333731050405350931310131043331313004310a3131010631313331040531310934313136063131053a310931314e0431313331333431310633311731310e0431313431046031313a3331063131303631310531040c31313004313431313333313137333131380431310431053531313534310531315f3431313631343331310f423104010e3131050a31043131043731313304330c3131343331043131041f3131353a3131050531314731330a3131013331333131300131314031040131310a0431043131043431310131053031314805310431310438313151313c3331316030313104303131330431053131188331310131040931310504313831313a0d31313305010431310401313331318534313110314f043131333831053131463531313a04313104013131053101303131333531043131333331310131303831314b0c31303131333331310a311c043131040631103131390531315d31333531313533313109333131015f31043131040531313531383431314101313331310452313118303131064331310705300531313215313031073425053105310f323131325b310d133e313101333132313132063131050a05073105070531323131323331311a31052105050605313031313333313134065f323131321a314531310505313101053105320831317031383331310c07313231313209313133310805313101063106310f30073131323105113105060531053105153231313231013331313453313106323131323431053131340c31313031343231313208310131316538313133310f073131050131083131173231313207330631310933313031310132313132093131050531313c3133323131323331073131065f313115310532313132053107320831060a09310531050d4c31314e31323031310532310931313e063131330731313332313132310a06313105303106313105053131323133343131063331380531050531313e31321231310a3231333131340131310131323731313732310507053131103a313331310132313132315f403131330d310531314432313132311e103131010631323131320531313b050605313137343132313132083131650a3131015a31313331320531311a3231013131450731313431323f313133323106313132083131053137343131333931323131323331313e31483b313134013131053e31313032310a3131333331314031323331310732316131310537313108051d05310a180631333131063231313211060c31313334310531313432313132363131010c31310531373231313209310d313133333131343142323131324a3106313133323131323110343131053e310a3131050531313231330131313433313106323131323431593131340531313005340531313236313331313a193131381f05303105120531063131330731310931073331314e32310b31310505313136053105070631313231063331310f343161313183323131323134053131375931013131182f3131330532053131373231303131191531313c3132363131333231313330313142333134313101323131323105423131623831073131333231313205310532343131010734333131304331323131320d313133053a0531310c303106323031310532310731314236313133313238313130323106313101303131053133303131303331323131323d31313d31050931313d053132313132333131420931310a0731310631323931315f32310531310d3e31313431323331312b3231130531050531311531333231313233313331310706313101310532313132343105010531313036313231313230313106313a343131330a31323131320731313431093231313201310531313011313107315f3231313236313431310101313133323131323331313c31063f3131053431323131323431313b3133073131073331080531050531053006333031313433310d3131062e31313031053031312a053105320531063e3231333131303531313831321d31313332310531310806313130310b063131330b3105313132303131063168343131050831323131323e31313320313133333131303132353131353231013131340531310131320b31315032313531314a4731310531300631313246310631313333313135310132313132013131050f3105300531323131323331310c31063331313e34313231313205313101310a3231313220312e3131050531310105460531313201313331315f343131010631313226313133310c053131483831323131323031313f31015f31313335313105303105010531303131333231313231083331310939313031310505313132053105790a313134310c3231313235312c3131355f313133310932313132613134313101323131320508053131343831123131063231313231303531313349313133323131323331443131010a313135310532313132053130313133333131103132353131053231343131010131313331321131310132310a313106303131050131310505313132313356313101333133313137323131323105013131010531333131350931313831320631311232310531313c6231313b3132333131063231311a3a313133063105313138323131323135483131403431303131343231313209333231313233310c3131350131310531053231053205311c31313333313101323131320931310c3105483131210531053131323531310631353331310968310531053c01313135313032313132403106313138373131333130323131320a31310c8f3131050631323131320131313331333531313533313231313244313137063a093131335d310531313032313132313b30313105433106313109323131320c3131333331313031093231313206310e31310505313137313332313132333137313105053131323133593131403331333131533231313231053031314505313136323131326231333131373e31316131303231313257313431310a01313101303131330631313d3132373131053231013131050531313031323d31314c323131013331310630311231313632313132310e053131343531333131353231313205320531313032313331311a143131013132183131333231053131365f3131013531313d323131323134203131333a314e3131333231313231012d313105013132313132393131333101053131353031323131323e313105310c0131313337313132433131143231303131403431310531320631313632313531313333313106310539313134353132313132333131393130333131014e31323131323b31312b053131473031310131323331313632313631314835313133313205313101325f
  | 94 => 0x330a050631310c3030053105053105060631041293050431093104010634313107073001340a31310f312f1a14103131070704313131040605063131313104425f043131080407070b04313131311030053105341630313131310833050631313104090505043131313130091c33313130093131313108014008313131313001040805040406313104053404040931310a04313131314833100431313131840804140731043114040407313131315004063107070a0431310531333806343131103104011230313131310434080a3131043031313131340404333131313133370805313131313337613e313131310433043106340401313131313c04043c31313104303037043131050405345104313155053131053105370f9531313131303310043131073149331504313131310a0c31310634070731313131524e360631310431010404093131043107040430313183043131313106340504313131315f010411053104312d04040531313131330431313806013331313131360c5b043131060e043131310401055f04313131044a043130330424313104310904043331310a3104396133313131310434073a313104093131313134380417313131310136070631313131012e010c313131310634313104833630313131313301342331310531051701593131313137333350313137013131313104330634313131310401300d04313131044d350c04313131040d043108040406313104310504040831310531045f4719313131310433053031310408313104310f33043a313131312145420531310531050c3a603131313124333131042f0e143131313104340a013131063134300138313131310f0106343131053531313131043a16333131313133010c04063408043131310435350a0431311b0931313131303a05013131313101300504053131311e5f0d0431313131333c31312201373331313131342b3d37313104050804043a3131043137040433313106043131313147190f0431313131345f04083131313109040435313131313d0431313335380431313131063333043131313137062f05313131313d370935313106340431313104350c38313131310409461e313131310d4a0554313131314b5f3131043305303131313104344133313105040509a104313131313833050431314f06313131314033553b3131313137343004313131313401340431313131383731315701353531313131333630013131043a31310431063304343131313135353131614734043131313130405f04313104313e040448313131313304041f3131063331313131330f40043131313134330501313131310406303331313131333a313130040433313131313004044b313131310462222431313131045d353531310406313131313535334131313131060431055f050508053131310707340531310d1d313131315b3a0a42313131310d06300b31313131063406323131313118100531055f3461313131315f330561313106310f32323a3131053105320634313130053131053105281b32313131310a331561313131310b32070631313131473231310707063231313131373051323131070508050531054e1601313131313233073101323206313131313432320d31313131320a240131313131325f343731310501313131310c3232333131313133323701313131313d3b053731313131095f31313233050131313131323430333131313134130c3331313131073e063431311430313131313240450a31313131320105370531313109321105313105310532313119010a053131313106341a323131063110323236313131313832323431312f3231313131813005323131313101381f30313131313261344e3131313132360531053232613131313130323237313131313233053731313131323c0733313132423131313107323262313131313d32053105060707313131314733050131310634313131313233013031313131320e0c0131313131393d013d313131310142313132300d28313131313234420131313131010f553231313131011029323131050631313131466836333131313133340a3231313131330134323131313107333131093c360a31313131523b4901313108313811063431310d310b0161013131050e053131313238430531313131320b650531310531055f100a313131310633313132303535313131313264345031313131130126053131063134350f3231310130313131314530383e31313131235f17323131313125200532313131315f06313134333348313131310c3f383331313230313131314b320810313131315f32053105343f32313131313733333231313131373205343131313119323233313101323131313135350a32313131315f0934353131313132330978313131313201313109323208313131310a323214313131313238300631313131323b1108313132333131313133323240313131313732090a31313131263640323131313156623131300601163131053133305f5f3131053105350132313131313433053231314b0d313131313733353531313131363706053131313133323230313131313432313137303832313131313d370932313131315a323240313131310632324531310532313131313409343231313131335f3131323d3837313131313206014c3131320e3131313106320534313131314332052c31313131321c36333131313132013131303232333131313135323201313131310c330535313131314830393331313010313131313206013631313131321d0634313131315f393001313131313419313132135736313131313233335f310a
  | 95 => 0x310a300405060b315f3031040c31170506040408070731310b04043131313a0431050e04120531310558313105310707070404370e1c31310604313131310d04310404308d01053108040431313134040405306006043131043a3131313104080b0404050101313107043131313133040431403034043131043331313131040704080c31050404010431070506043131392e31310431343031310c060437313104053131313104060431624a05043131010831313131333831313034045f3131103005310431050131313d38040631313405313131319b3431310704330131310f0631313131373331313330043431311e30313131313c0c3131013c5f3331314c040405313116043104045f01063131041e3131313104340431423c0733313105040431053111043131043330343131043c31313131044e313136015f04313104013131313104430431063a2204313105343131313138533131103304483131040b0531313104300431343630043131060531313131360631315b83333a31310631600504383131303431310431333631310604014c31310133313131313438053107070401313106463131313130333131340437603131385d313131310c3607316104060131315b3f313131315f3005310406053831313404313131310a333131050434303131010631313131382531310434013331313304313131310604310d343504303131300e0631043101300531010405093131080631313131093331310501040631310b1231313131300106315304303331310534313131313045310530045f05313105083131053106103131043508343131190431313131303a3131060435353131300531313131343731310433063e313109043131313133040c040431063135040804043010343131040d31310531045f043137335f043131390404313131050431310415063a3131040531313131341631313d373335313104053131313104300431343c0504313106393131313133353131380c043c31310409313131310456313109080c3331313430313131310833313133013710313130093104313128303105090418053131060404313131363331310412340c3131100d31313131013031310a0441063131050431313131593431310433533731310504043105310f043131043330443131040631313131046531313535303431310a043131313130043131045f33353131043431313131333631310a01064231310431433d0e043131040531313131043531313933040131311d83313131313383043112300c04313104343131313104373131065f334d313109013131313134330531464c043431313535313131313e33313113041009313106303131313135353131014204333131334331313131428331313341015f31313452313131310f09320531063105064405316108053231310e3f0531313105653131340932303131321031310731321931050f06650531315f213131313101333131050832063131060a31053131850531310507320b3131301131313131483c31313032093331310501313105313a3431313f3332303131610131313131370831310632300931310705343208053131050131310531382031310530343a31315f32313131312e32313130323006313109053131313111013131323308303131523231313131333231313205100931315f32313131313332313111190c32313132333131313132400531323f0508313101323131313134323131455f06323131323731313131320105311d0e05363131301231313131063313312e32303431310f37313131310f30110506960c05313105013131313134643131053206363131011d313131310b383131053230163131063b31313131130631313242303331310532313131314232313107320a1a31310b093131313133343131325f113831313d32313131313d320532313105313932073132330e0c3131061f31313131320631313001343231313e053131313101323131320f33063131320a3131313132343131070701323131134331313131326631313034373231313a3331313131303c313136093234313132413131313132333131331061323131513431313131523b31314901323331310832053131310532063132015f383131320531313131320805310635053231310d323131313106323131054f3535313108013131313132013131345030323131320c31313131323531313a30063231310930313131313433313133483238313106083131313132063131413034323131050931313131013f31313833323531313131050a3208313135353131313134133131013206333131050a3131313135353131083332123131643831313131330c3131613234403131303331313131240131310932013d313134333131313101343131323337063131353231313131333231310132110131310a3031313131060131313240333431310c3231313131373209313a062e3231310c0d31313131323405314b300506313130243131313137333131053410323131323d31313131323d3131353532333131054431313131363706315f17320531310534313131313535313105321d0131315f3e3131313134013131015d320931310633313131313a363131343215573131375f31313131330b4f4a3131313101373131063230303131053231313131303231313233063a31313535313131313319313134323630313106323131313135323131320133013131370531313131343231313238330131313230313131313209313157360c323131163231313131613231313234013331313235313131313233313133015f32315f
  | 96 => 0x3304040531040411040131040431063140040431050404050405310404310131070404423004043104310531042b31040f04040614310431043107313115310430090531083b310131273106013105310b31063131543134053b31335f3110313107311f053101315f314b31310f3101310531211c311231013101313133310a0406070404314d310804043105043133045f310404313731063104313104310904310a31040531043104313009310431043105313141310431043138303133311051050712310131093101313109313f311d314e08313331053137313108313708313b31051131333133313437311031383106313101313431833101073138313185315f5f31053105312531311e3137051431054131433130310131311631331005013107423101313031341131093115310631313331343136314e3a313e31040a060404310c31123104313104313404300504043134310c310431310431830431013104073104310431530531043104313d31312e31333133310c5f313631063101313106053e0516313321314f3105312731310d31383140310c053101310a05313d30315031433112313133313831013183073136310a3133313139313607040431310431070407310404313831013104313104313e3134310404313331050431333831043104313431310c31333104313b3331343104313d31313b31044612063131053106113005352a310931573105313125310b31123130203133310518310576310b3158313c31050c3133310c310905311f314031083131303145600404310504043304053104043135313a040431310431410430313404313b310604042b3f31043104310a313134313a310431370631333104313031313d31040c353143083114310a3105313108313a3106053a0a31183130310f313130310d053106313101313431253115053120310d313831313031333133310147313431045f3104043106312e3104313135312b0405313504310131573104313133310104310531313a3104310431354331333104310c313101310431043133453144313104040a2f04043104315f310405313531040401093104310431053131373104840404313104310a045f313304313631053104313104310b31143134333110310510310542310a3130311231314e31333138314305313031093134313109313483310131313331603138315f34314431113133313135313f31013136373133310405383104353104310431473d3104310431413131333104310431405131043104093104043133310531043131043101313031330431123111310431313a31330531013131363153310131553331093135314a31310131333133310117310131313731342231353135313331310131353130310930315f3130313431310131063108313205313031620507313132313a3105313232313d3101313231313231303206053131073132310631016531053106310a313106313205323133253132310630073b303105310531013131063108050931050631013142315f313168313315053d31313a31303147313c4a310c3107310c3131333107310731300131303107310631053231053105313232310c3116050c31313231a23161313232313431313205012431323108313731310131323132314249313231053143313144313230310931310a3109050131330731303105310731310131013145313433318531310531380c31373106310731313331403130310f343130315c3133313108311f05310a053120312f09123130053107311131303105303133310531340f312531063a316101310a31063105313134310b3107315f0631303130315f31313a31381f3105313132310c311a3132323133312e31323131323140310c3132323138313132313005313231323130313126313231323101073132313231103131333132055f3105073106313631013131073133310931070531303139313031310d311a0c3107313133319d3185310710313c31373133313137310a310931340c313331313031323231303101313231313231013137313232313331333132313132313432313a31313d31323132313c3431323132313031313f31323132313b103132310838051606311a311c316531313031380d0d31016131053105313531310131305a313a310538313331053130613130311031643131353101313431610a313a313105313232310e313031323131323130063a313232311431063132313132310132315c31313b3132313231330831323105312931310131323132313f333132315b310531310f310a31013134013133310831063131373134313531330131303131393157053135313531303131083135313331483a314e3137310131313331016131323131323130313831323231303109313231313231013137313232313f3131323112303132310531393131383132313231333731323132313531313431320931263131053132313231120a31323132310531311231323132310961313231050631323231113109313231313231333130313205313831063132313132313706313031053431333133310e363130310131093131303109313f313734311831315f3135093101310c31133131373101310a315f3b31333133310931310b310931323159363132313231053131363132313231543531323132313e31313531320531323131323130313d31323231013101313231313231333133313232312131313d310105313e315f3136313140316131333134423130313031383131333161063133313134315f3147310f6a31333138313031310131683148313334313501
  | 97 => 0x3031050b31300c310424340404310504300a0430070504310504053108313128060904313031042d060431343104073104371331043131330b3131093134013107403031333131060405310404340131310104310931315f30313130310433310731040c31050431050405315331310704053104040728313137013101313105300431050804073131060431013131050931313031283331040507310431310405330531163131300431310404330531311a0431063131340531313331040131310409310504053333310401310a0431050605310831315f04313104313305315f31313f3106333104054d310431310433313130313704313104063133313109040c0504040706040831310e0533053131040831373131050531043331a104310a0431013104383131370431333131063a313101053305310407333104313104043107040430333131053431093131303304315531040631310804313331310c060407310a313105053131333130043131050131123131060431313831340a311005040512310401090431073104343104072e31043131040631313431300c310431050404370a3131013931053131330131314e3104143131330431183131370831048305330431310433312331315504313133315f3431313e013105313133040a063104313138343131053137073131043331063131343031310a313c3331310430313a0431050531043331090431060507051031311a04313104040529315f07313e05330531045333310431313405310433311d043131043631053131331004310b0704423131060431333131360d3131070533053104403331043131040b0506310731313004313104310530313160043133313134073131053104183104140104043131041205310531060131310406310b3131600a313141313033313a043136310406310533043134313130193131053130423131344531043131040431050404302d3131340731053131330731313031044131313304310a313107310433310131314b3631313031013331310936310531313333313104312d3a310631040731050431050405312131310c0405310404340f3131250c313631310504063f310431313307313130313e363105040531563131380d313130313334310a2304313031314d0131313031043331040111310431313333313134313a1c31043131043109073131073031063131343831311731043331310504315d313136073131433136333104050631043131043331313931070431310436313331313431090431013131050531313331043031310538310431313e1c3131093105103105330531013131300431310431330531312704313631313a0531313331040131333131373130043131043931333131010431313b31333831313433310c3131615a31043831060431110430052a04313704310604042035313110063133313130040d08040405310405310533310a06310a041031303131013031310631050431050a0431303104385f04310605040531043009310431310405313133310601310431310404010f3131083431333131604331310831330531313a3331343131453031310a05330531040c33310431310405310433313804313104343105313133311c04313331313f0a3131053104343104353331043131040631313431833331060538310131313e043131043105353131580431333131060131310531343c31053131333101043131044831053131330431310431053431313305312d3131010c040631080431350a050405310d0431315f33310631313404313104314933311b313106310530310433053104313104443131053106043131048d31103131050504053331041e31310f0431053131331131310131053d31313305310431313c313e333134313137043131043135333131340431053131333331310631373531040f0831043131333331313831300a3105040531093131603531314a313304310631313431043331310504314a313101333131353134683131375f31333131040431310431343a3131086931123131382231313b310433313135343109313101313305311d3131013a31313731333431310c1031013131050431313331851431313733312f31313a04313104044e3331310e04310531313333313137310406310605040531010431310401310c31310504313104313433313105523109313106303131363105353104330531043131040a313105315f0431310434311831310531010431053131333331310a310434313133053104313104063131343133373105040531303131094c31313031330431315f0a311731310504313133310934313331313a31380c313150063133313135463131433133043131043331063131345631313c31043331310504310631313433313138313e0a313106013133313137313530313631313d0431313331063031310535313a31313f343131363104423104313104040c063131013531333131300c31310631330531313433315331313531043631303131063031310131340431310934313331313004313140312b3031042e343104313104053131333183523131043c313431312938313151310504310631313431330531313633312331311e053131333134433131094d310431313305313133310a043131046131053131330431313431053631313305313531313a040c3331043131346131313931303331310475310531313333313113314b043131060431333131013531310531042e31310133310431313d0a31315d313533310431313531391631313305313d3131363031310531551331314104315231310531345f06053105333231310608075431053305310a3131083031313e053205310d31310f31013231310534313031310a09313132310d063131425431333131305c0531053101063131410731323131320731310631093231310501310831310705330531213131060a31314f31320531313f343132313132053131333101433106320f313b05310505310533313e323131051c310c313106323131323105533130313101053305313106333132313132053131333141323131322d31053131331531310931320b3131503231333131300631313431330531310933313231313231050731063131343231313231050a3131063231333131070131310531323031073108080506053131300a310d31310705310533313201313101323105313133073237313331315f0931310531303231310c333130313101323131323108333131051e31323131320831310631050a31313207313331311530313105313732310531313331320c31310132310531313330313142310506313133053132313132613131373105323105320531073131063231313231213031313734310a31310531013a3105313132333131013101343105320531373131010631313431333231063a32310c31313b063131343132333131013b31053131323331313e313407313231313231493731310652310931313c0131315f31323331310532313731312e05310533310c093109303231053131330c313129310510310533053132313132313833310a31311232313132314c333106073231053131330631313431324a31063210313331313006313105310d3231310f33310731310632313132313433312f313114310570310533053132313132013131053156323131323631303131381f05310506013031070b0931063131344831315531323331310532310131313605320531013131370731313031333231313006313e313140053131323137593131010631053131323331313d3143303105320531063131340131313c31333231223131363132333131053231303131373331310131490b31312e383132313132050a0531073131384131313005320531310901313231313205313133310106310631313231011731314501313331313e0e3131073132053131123231303131060c313109310732313105303110313106323131323150073131073431333131423130013132313132053131333101343131324631093131830631313431053231310538313931310a3231313231054d31310f3231333131612a31310531323431053131333101323131320631053131333231313231053d3131330531063131340a31312431330531314633313231313205313133314a32313132363105313133315132313331312c013131053132423131073331323131323431313b3161333108053205063131341c31313006050931150601313231313223313105310c37310531053231066131310d0131053131333431313031320d3131330531013131303431060105330531313206313731313a0531053231303031310b3a310531313331340831323131325f31310531303031313233313831312d0131310131503231313013312631313532313132313b333131343231053131333331313531327831010531053134323131320e31353131373231313231143331310534310b3131011731310131052531053305313231313224313105314832313132013134313105310f3231053131333331313431320c3131330531323131323031313f313335315f0531053132013131063231013131050a3131373101333131053931323131320533053141313161323131323133053131083231063131340531313331321031313230310531313333313109310c3231053305310a3131013231313231330531013131353106333131053831323131323331314831303231313240313331310132313132311f133131343e313331315f01313138313205313101323130313101310534313b3131012731315f31053231311037313331310832313132310a06313101083132313132053131333101063131320c31303131370131313b310532313531315631320531313d3231613131350531313331353a313140343132313132093131063101333131053a313231313233313135310632313132093133313113314b323135313105053131333132303131050f31323131323531311431050631053305313431315f093131323133053131343231303131050531313331323031333131303134323131320c3133313106323131323133353131353331443131370631313405320531310a32311a3131380531313331340931313043313231313231060131333131533231313231013b31313032311031310b4231313731323331310501310931310b0c31313531053231313530313331313e323131323145533105313133313b193131373631323131323b313101313c3231313205310b31310131360d31323131320c31310531062831313233312431310d34313112314c32310a31313f313235313133323134313137153131053142173131343531323131320531313231106431313430310531313312313111313230313133323120313101313233310a3131351731313031413231313e3a313431313332313132315f063131353231053131333331311c3132573131330531323131323e31313031333731323131323130333131050e31013131013331313431325131313632313331315f06313134313a323131326b3136313143323131323134333131054e313b31310631330531323131324f313101313346313132423101313105353131333101325f
  | 98 => 0x330a05060440310431310c3a0405010406040731371704310b041c103131043030051205045f31310531050604312904070431310537313131313783313104425f043131050b043108040707313104010405313108013131043105043131305f0b04313106053131073110013131331104253131400b313131313433313130010408050407310109040606315f0531313131042031310611935f31314c043131040501043131013004093131604a3131313104073131333801533131273431311031040105310510125f31313d043131313122333131013405013131041931313131048331313733080a3131330431313131308431313c0401333131043c313131049436310504055704313105013131043161043131253404053131423c313105040546313104373704313130333131043101043131524e040731313683313104313d0406313643040931310c3a313105310424313138533e3431312533313104310704053105300401313106363131313104333131360a053831315b043131060e043101043131313104390531053630143131043031313131383331313438053004313804313131310412313130334001313104833131313107393131013607063131041531313131012e31316004050431313701313131315f3031310433010c31310429313131313415313138043a333131383431313131333b313104095f0d0431060431313131043731310f0a05300531040a31313131060131313033430c0431050431313131040d3131305f06053131043a313131313330313130453c053131040631310531050c04313704010431310535313131310a343131043a44303131045c31313131353331313437100431310e33313131315f3d313133010c0406523131043508043131142a31310431050431312e01043a31313733313131040109053104010a043131180a313104312c3331313460045f31313d3731310405080431313c3004353131063c3131313104303131333501373131380431310431010431313a5604333131010131313131040c31313033343031313304313131094e06043109042f053131043531310604135f3131043301043131053031313131372004310104090b3131043e3131053105303131043406043131413331310504050931310436300431310a333131043106043131571304303131353531313131013331310416050431310101313131315f043131333604343131301431310401313143133131043106333131353512093131393331313131043031313383043831314b0f31313131360431315f37053f3131400431313131043a3131343305013131460431313131043431313e333f843131048331313131300131313535353331312304313131313338313142833738313133413131313109623131010431055f053131324405080531651131310e3108060531050909383131060c3131313107073131065783053131301c313131316132313112333208313105613131060a0f32070501053201313105373131313132473131483c01053131303231310531053231310a34066931313f33313131313207313137304a01313108323131070508050608313105310542313138255f013131053031313131060131310832160131310c3231313131323331310d0a06013131323331313131304431313332303931310905313131313a4631313332073231310f30313131313d3331313240050131313207313131310930313134323d323131102a313131313b0131313208055f05310a0631313131093231313033134e31310732313131313234313178201105313136013131053105323131342d30063131053231313131323a313125381f303131053231310631323c31310a01360531313242313131313318313142322e01313137323131313132013131333430513131320131313131073331313d320531050631310c3207073131323331310631011b313132070a323131300a313131310133313101320530313132773131313130303131323434323131420131313131010f313132013c32313130343131313134323131303c320731313613313131314241313132332932313133073131313101323131523b323331314901313108313011053105320629313132013131310509053131323005323131353531310d310b013131013230013131054f313131310f343131320b5f323131345031313131130131313235260531310e0831313131013231313433320c31313348313106313f0a3131325b0f32313141303131313133323131093f320131313833313132303131050f313131310132313134181d0531311c3231313131326131313535083531310633313131314b32313133160d1631312f3231313131323331310a285801313111323131313132333131143445123131323331313131013831313332093a313101323131313132013131300105353131324031313131013431313732090a3131265431313131265431313234050c31311730313131310d323131373330323131053431313131015b3131323d32333131353531313131333231313637060531315f22313105310532313135353d0a313105323131313132373131340132303131095d31313131613231313a360b2c3131343231313131320c3131335f3131323031311d3737303131013231310531053d313130320e34313132333131313132343131330e35353131343231313131383331313532335f3131326b313131310c3331313432053d313132383131313109473131320140323131573631313131393031316832013331313234313131313448313132333532313133683101
  | 99 => 0x31930a050434310404310504383193313104310e3101040d05310431203141310604383108310431060d040a3104314504310531343106313106310131303104312d043805043105300408311b310431098831610405310404313d31053108310531063104313031046c31043106310741310a31093133313134313331043101043108040731073108070507040d3104370504311131053105043133310731070a060417070431013031093134310431312531093134310404313431483183311004483105310431310531303104315504313031013112313130310c3130313304073133313c31383031333104313431313331013104313405310831303104313005043130040531050431053101313606315c3104313a3104053104313d3130310c05060407310404315f313031343105043133313031340c31333140310c310431013106313d3131513101314131333431043130310e313104313031333183310504343104314b05315f3107310431311031303138313304315f3142313331060431013101314d053104310a31303104063104053731333831533104313331043105315f31613131433136313c31340531043109313c3131043139311231360701310a040531040431063105313d31310431373101313a5f31043139313431073107314a313331310131333136310104310931333107313133313b3101310431040d35060504381131043105311231043a0604310631352731063104313031040530311331053105303133314731040a31043105310a313133313031303145310605090430310404313531343106310504313331343106013104313531353130040b31603104313109312531043133043101313f3130313101313d313331040c31043117310c310a043168050631331331013104313431043431043133313c310531010438310404310131853138313104310c315c3133353135310631333104310531013108313138313031343138053104310131433131043134313d31013141313931333101063130313331043131063101310a310404314731343106313531093104312e310418310431053106610405310b310431313531343104315f06043145054031330631043101313331040631043133310142313e31333141310531043109313b313104310b3101313420313a31043133313144313331383137310a310c3106313d043106315f316131310431353136313f3631043148313431040a31043111310a3a310a3104313631318331383104313001313731013104310131043105310631313331523130311036313431043185313127313a3134313305043133310931010f3133314b314931313331363186313d333144310431013104315f31303134313134313e31333136403133310131453131043101311c3109320b053130310c3131123101075f313205313231063110313132051d310a31090d0f3101310531063031343105313231090831343137313232311a312531303106050a3107310531050731053132313032313e3105310631310531013107313231660532316131344e3137313231303105013133313231011731333159313231070e0501065f3132323130310631523105323105310631303431053109310131073107313c313231310f31343132313332310131073107313107314431333132310531303132313b05311d3134313231310731073134313232313431383133310a31053132310a31314d31323108313c0531383130313231313b310a31323112050631050a013113093105310e3106310c05313231073106053134313231303132313c310c3124313110315f3133313206310531013101313132313a31013138313431060538313207310731773133313132315a3133313401313231333107310531103106313231311e314731323137323106313631333131303133313d313205313231303101313132314f31343106403114313231333131363132310131420628310f314131320631373139313031313231373130311c0731323134313e3113310131053137313133313031303132073132313a3139313132310131613133055f31333132311b34313331373132313133313f31373132323101315b3134310831323105310a31310531063112313a1531383108311131310931323130313305303105310c313232310531063101313105313531063101053132310c311f3132310c313b315331314231343133313201310531303137313132310b3101310131063153313231330131683134313231310b31013133313232313431333185313132313a050131330e31323101313331315231323133310101313a3132316b31053106310a3140313130310c310631320831323151313331313231333117310a3130313c310a3132323161312131373131323108313a31371231323106315f3101313431053132313133315f31323135323178315f310931310131343137313209013132310531613e31013105316131314a311f313231433031303106313231433132310931333105323133313431060d3135310531303131333132313631370632313731303130063132310f313b31050631323140313e09313331323106310c31093142310c3131373114310e31320131323101313631313231013133310130310131063145313116313231143133343106310d313231313031363132315f31053134313531350531323161315f3131453132316a31333a3161313231333137310531343106313132310131013143053134313231303131393132313431063138310931333132323138313331353131323101315f31010631323101310168
  | 100 => 0x3104330406310b3a3131070531040a04310405040705063305310c0131314d04060831311e043131040104312105313109120631050431310401313133073131070431040501313140073131060431310f043131010a31315b3331310504313107312d053131060404050433313105300531333731310a0404310405313183423105083304310409090401040531060b0b060705043104383104370431310508050431045f3331313309313101043131010405314b053131052531313b333131300b053104050431050431310c3331311d073131040b31313004313137053131310437040531334931313b013131300431310933313105303131010131313304040704313033313133113131040e0431043004310105313105303131043331310a070f0904310405310405043131373331315f01043104303131070431313405043104060531330d31310101043104050405043331310507313111303131332006383131040931311a043131073031310561313104333131330431313a383131100531313004053104330431058d31310f5f31311e04313104053131303431310431045531313e30313108053131043f0431046031313a3331313340313104370831053a313183330431043931313437313138163131300431310430313130330433313105383131300a3131333431310405313107303131013331310407313133303105040a04310604310438300531053631310433043107043131560631313104050431050a330531330131310b0431041e04313107343131050c313130331031071d0431040531040504313106333131010d0431043631310104313193050b043131303031313633313105043131330431310b0731310a053131360431310406043105933131433031310409313104050431063731310133313104413131313142050431041031310133313105340531330a3131041f3131380431313d0104310416313107343131300531310407043104073131093331313334313104880a0f3131043031310704313130053131233331310430313134043131330b31310631300531040104040504333131055f0531060a31310104043104053131234a043004310f0531310509313104333131040631313330313143363131040531310a20313133043131043031310d05313101333131050431310453313133343131043104333131054e3131393631313338313104053131363431310f333131393607043804053133073131064b31311104313101333131050a3131365f313133340701313101043131040531313601313105143131253331313330313134603131050431310a333131330f31313a043131010431313405313105303131363331313131524531313004313104093131303331312437313133043131042e31313b053106300105040804043104133131490531050b0606040504043104010531331704130405223031310a05313104353131040d04318d3331313337313104103131053031312a043131040604313a0131313d420531290431310409313106333131043104063131380531310530313104330431043e313133153131092c313104453104050431051933053133063131010431043004313109053131050b31313433303331310504313104303131333031310105313101043131043331310534313106043131301d313109333131050431313304313101343131010531313e0431310531330131316004313104053131343a31310538313130333131333731313d010c17083104080431130431310a063131300531310401313108043131053531313104370431313034313135333131053a053133043131303f313101343131100405310901043104353131080431310a013131053431310433313133043131083c35043131331b313152353131300431310633313105303131248331313304313104010431060531310501313104333131043a313133383131060a31310405313131315d0c31313357313151043131350531313433313104013131433531313326043104333131059031310134313133433131040531313038313101333131341c0530313104333131330431311f353131013531310437313105043131833331313004310406303131350b05313004313110043131054231310630313133043131060561333131050404310430313133353131060531310c043131043331310519310460043131404e31315f33313105040531330431310f613131490531313404300a313172043131043031315f333131305f31313304313104303131303431310509313104333131330431310b0131310a06313104053131050431310933313131310904313130053131055a31314e333131360431313335313142363131013431310635313133013131300431310c0531310a3331310434313130043131333733043131090a31313c0531313804313105043131343331313325313101363131043104383131370531310501313104330431041f3131333031311e3d3131043501053131042e313137043131054731313340313104013131350431310e40313104013131060a313109053131041d3131043031312a33313133393131045131313131055f313104333131333531313001313134433131040531313d3731313a330531331a3131340404310405313101093131054631310f33313133013131463a04393131333431312330313104053131043331310539313138343131330131313a3331310504313104373131335f3131103431310104313104333131395d3131313104363131356031313433313104353131333531313e3631313805313104063d3005310e05093105060a311733313130253131333231311c140531060531310d3132060531330909313818313132050a053233313105493131370d3131320a310583333131053207313238053133340631010531310132313132333131051d0508313150333131070c3131060131313209313127053131055731313233313106073105510131313705313113323131053231313033313109083131533231313131050c31310832053132303131340831310145313130323131323e313101333131083231310605063105083131193207316432313133073131343731311432090531313032313132333131053c3131073e31313032313132343131463031310706055531053233053133323131384e31310906313132053131053231313e330732313105013131300731313332313106053131373d31310a3331310532313130053131323031313a063131053e313133013131323831310732313134013131053133323131303a31310f0531315f32313105323131343331313301313144323131320507313012313101333131323b053132373131420131313005313132010a30313107053131053231310133313101073131320c313108323131453431310608313133253131381b31313205313132333131053431310f303131323e313131310a3331313248313108323131334031313e053131323c3131303231310501050a333213310f010c31150506310c3211310532313101330531336531313432300c31313307313106013131300531310d333131053231313230313133343131063231310537313130303131333231310a053131073431313d333131053231313131300531313732313132333131341705313319313109323131320531313a381f05060731310530313101320531330131310b053131323431312a32313105360506313137333131330a31310c3231313d3231310605313105513131013231313a2f053132053131053231311033313130153131323d313130323131303c3131313130323131333431313c0a31310732313107323131053731311434313133320530073106333131330a3131320f3131320d053141053131050c31313233313106310730313132053131053231314233313106303131323e3131013231310e053131321905313338313127343131323d313132333131051231310737313132420907313132303131063231310f303131050a313132333131333231312a343131130531313b32313107333131050a3131330631310132313132053131430131310531323a3131073d313134053131320731313238313130333131333f3131323431310511313147323131325d3131180a3131010131313032313132113131073332333131054d3131015f3131323c313132053131340a313141333131323b3131080506313006053115083131053031310d2e31310809313150053131320831310506330d3131321031310e323131303831310534313132330531333231310130313105353131083305310661313132083131324d31313c05313105303131323320333131050f3131093231313330313137053131323031311432313134213131303e313109323131323005312505313106333131053231313201313133353131310532333131055f31313534313132093131320531310b37313101333131320131312e0531310a3231313233313105280531333c313134323131323a31316817062631312805313105353131323331313230313133343131305b3131323f3131310530323131050131311d3d0531333231314005313130083131173331310532050a31311732313132013131793431312c30313139323131051f3131353331313032053130053131053831311c32313112323131334d3131083431310c323131313130373131333231313201313108353131013331310532313132013131330a31313e0131313234313105323131013331310a5531313201313135323131290501053131060a313101333131053231313332313155013131343a313137323131330931313201313130323131353831310562313132333131333231313c3b31313131053231313a33313133343131383231313932313101353131050f3131343209310c010531333231313244313135053105353331310532313132343131330132093131063d31310d05313132013131055331310a333131330f313132303131050131313532313132563131093531310635313137323131053a3131383331313131324b31312f0531310534313132333131320b3131330131315b3d3131323706310532313183330531333731313032313106323131353831310509313162320c33313105323131325d3131330b31310e05313145323131323331310537313130053131110b31310633313105323131333231310c3531313005313153323131313133093131583231313235313137253131054031310b32313132363131092242063131053531315f323131333d3131010531313201313136323131050e3131313112323131303031310e333131363231313332313186373131300531313532053133453131323431313532313183013131055f3131323331313332313136013932313133403131303731313d323131303231313530313134093131333231313261313101053131051931313233313132013131330931310c40313132053131313140353131325f31314d3231314005313162333131320c3131343231313361313132333131050131316230313132393131323c313101433131273331313201050131313233313133323131472d31313734313132053131053231314833312e
  | _ => 0

end UnitCounts

namespace UnitCounts

private theorem checks0 :
    (treeCheckChunks (wordAtPacked (treePackedData 0)) 0 [] 13 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found0 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 0 := by
  apply using_tree_certificate (p := 13) (ps := []) (single := 54) (word := wordAtPacked (treePackedData 0))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks0
  · decide +kernel

private theorem checks2 :
    (treeCheckChunks (wordAtPacked (treePackedData 2)) 0 [29] 5 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found2 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 2 := by
  apply using_tree_certificate (p := 5) (ps := [29]) (single := 54) (word := wordAtPacked (treePackedData 2))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks2
  · decide +kernel

private theorem checks3 :
    (treeCheckChunks (wordAtPacked (treePackedData 3)) 0 [] 5 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found3 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 3 := by
  apply using_tree_certificate (p := 5) (ps := []) (single := 2) (word := wordAtPacked (treePackedData 3))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks3
  · decide +kernel

private theorem checks4 :
    (treeCheckChunks (wordAtPacked (treePackedData 4)) 0 [] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found4 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 4 := by
  apply using_tree_certificate (p := 3) (ps := []) (single := 3) (word := wordAtPacked (treePackedData 4))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks4
  · decide +kernel

private theorem checks5 :
    (treeCheckChunks (wordAtPacked (treePackedData 5)) 0 [5,41] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found5 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 5 := by
  apply using_tree_certificate (p := 3) (ps := [5,41]) (single := 3) (word := wordAtPacked (treePackedData 5))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks5
  · decide +kernel

private theorem checks6 :
    (treeCheckChunks (wordAtPacked (treePackedData 6)) 0 [5,13] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found6 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 6 := by
  apply using_tree_certificate (p := 3) (ps := [5,13]) (single := 59) (word := wordAtPacked (treePackedData 6))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks6
  · decide +kernel

private theorem checks7 :
    (treeCheckChunks (wordAtPacked (treePackedData 7)) 0 [5] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found7 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 7 := by
  apply using_tree_certificate (p := 3) (ps := [5]) (single := 3) (word := wordAtPacked (treePackedData 7))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks7
  · decide +kernel

private theorem checks8 :
    (treeCheckChunks (wordAtPacked (treePackedData 8)) 0 [5,41,137] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found8 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 8 := by
  apply using_tree_certificate (p := 3) (ps := [5,41,137]) (single := 56) (word := wordAtPacked (treePackedData 8))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks8
  · decide +kernel

private theorem checks9 :
    (treeCheckChunks (wordAtPacked (treePackedData 9)) 0 [41,73] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found9 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 9 := by
  apply using_tree_certificate (p := 3) (ps := [41,73]) (single := 6) (word := wordAtPacked (treePackedData 9))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks9
  · decide +kernel

private theorem checks10 :
    (treeCheckChunks (wordAtPacked (treePackedData 10)) 0 [5,13,41,101] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found10 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 10 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,41,101]) (single := 56) (word := wordAtPacked (treePackedData 10))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks10
  · decide +kernel

private theorem checks11 :
    (treeCheckChunks (wordAtPacked (treePackedData 11)) 0 [5,13,29,41] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found11 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 11 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,29,41]) (single := 15) (word := wordAtPacked (treePackedData 11))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks11
  · decide +kernel

private theorem checks12 :
    (treeCheckChunks (wordAtPacked (treePackedData 12)) 0 [5,89,97,173] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found12 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 12 := by
  apply using_tree_certificate (p := 3) (ps := [5,89,97,173]) (single := 56) (word := wordAtPacked (treePackedData 12))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks12
  · decide +kernel

private theorem checks13 :
    (treeCheckChunks (wordAtPacked (treePackedData 13)) 0 [13,37,113] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found13 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 13 := by
  apply using_tree_certificate (p := 3) (ps := [13,37,113]) (single := 3) (word := wordAtPacked (treePackedData 13))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks13
  · decide +kernel

private theorem checks14 :
    (treeCheckChunks (wordAtPacked (treePackedData 14)) 0 [5,13,29,37,113] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found14 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 14 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,29,37,113]) (single := 52) (word := wordAtPacked (treePackedData 14))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks14
  · decide +kernel

private theorem checks15 :
    (treeCheckChunks (wordAtPacked (treePackedData 15)) 0 [5,17,37,89,97] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found15 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 15 := by
  apply using_tree_certificate (p := 3) (ps := [5,17,37,89,97]) (single := 3) (word := wordAtPacked (treePackedData 15))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks15
  · decide +kernel

private theorem checks16 :
    (treeCheckChunks (wordAtPacked (treePackedData 16)) 0 [13,17,37,41,89] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found16 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 16 := by
  apply using_tree_certificate (p := 3) (ps := [13,17,37,41,89]) (single := 61) (word := wordAtPacked (treePackedData 16))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks16
  · decide +kernel

private theorem checks17 :
    (treeCheckChunks (wordAtPacked (treePackedData 17)) 0 [13,17,37,41,53] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found17 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 17 := by
  apply using_tree_certificate (p := 3) (ps := [13,17,37,41,53]) (single := 3) (word := wordAtPacked (treePackedData 17))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks17
  · decide +kernel

private theorem checks18 :
    (treeCheckChunks (wordAtPacked (treePackedData 18)) 0 [5,13,17,53,97,173] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found18 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 18 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,53,97,173]) (single := 52) (word := wordAtPacked (treePackedData 18))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks18
  · decide +kernel

private theorem checks19 :
    (treeCheckChunks (wordAtPacked (treePackedData 19)) 0 [5,13,17,29,61,89] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found19 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 19 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,61,89]) (single := 24) (word := wordAtPacked (treePackedData 19))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks19
  · decide +kernel

private theorem checks20 :
    (treeCheckChunks (wordAtPacked (treePackedData 20)) 0 [5,13,17,29,37,41,89] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found20 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 20 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,89]) (single := 57) (word := wordAtPacked (treePackedData 20))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks20
  · decide +kernel

private theorem checks21 :
    (treeCheckChunks (wordAtPacked (treePackedData 21)) 0 [5,17,37,41,53,149] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found21 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 21 := by
  apply using_tree_certificate (p := 3) (ps := [5,17,37,41,53,149]) (single := 3) (word := wordAtPacked (treePackedData 21))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks21
  · decide +kernel

private theorem checks22 :
    (treeCheckChunks (wordAtPacked (treePackedData 22)) 0 [5,13,17,37,41,61,113] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found22 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 22 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,37,41,61,113]) (single := 57) (word := wordAtPacked (treePackedData 22))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks22
  · decide +kernel

private theorem checks23 :
    (treeCheckChunks (wordAtPacked (treePackedData 23)) 0 [5,13,17,29,53,89,101] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found23 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 23 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,53,89,101]) (single := 12) (word := wordAtPacked (treePackedData 23))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks23
  · decide +kernel

private theorem checks24 :
    (treeCheckChunks (wordAtPacked (treePackedData 24)) 0 [5,13,17,41,53,73,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found24 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 24 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,41,53,73,157]) (single := 56) (word := wordAtPacked (treePackedData 24))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks24
  · decide +kernel

private theorem checks25 :
    (treeCheckChunks (wordAtPacked (treePackedData 25)) 0 [5,13,17,41,53,73,113] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found25 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 25 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,41,53,73,113]) (single := 30) (word := wordAtPacked (treePackedData 25))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks25
  · decide +kernel

private theorem checks26 :
    (treeCheckChunks (wordAtPacked (treePackedData 26)) 1 [5,13,17,37,41,53,61,101] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found26 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 26 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,37,41,53,61,101]) (single := 56) (word := wordAtPacked (treePackedData 26))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks26
  · decide +kernel

private theorem checks27 :
    (treeCheckChunks (wordAtPacked (treePackedData 27)) 0 [5,13,17,37,41,89,137] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found27 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 27 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,37,41,89,137]) (single := 3) (word := wordAtPacked (treePackedData 27))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks27
  · decide +kernel

private theorem checks28 :
    (treeCheckChunks (wordAtPacked (treePackedData 28)) 0 [5,13,17,29,89,97,173] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found28 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 28 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,89,97,173]) (single := 52) (word := wordAtPacked (treePackedData 28))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks28
  · decide +kernel

private theorem checks29 :
    (treeCheckChunks (wordAtPacked (treePackedData 29)) 0 [5,13,29,37,109,113,173] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found29 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 29 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,29,37,109,113,173]) (single := 6) (word := wordAtPacked (treePackedData 29))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks29
  · decide +kernel

private theorem checks30 :
    (treeCheckChunks (wordAtPacked (treePackedData 30)) 1 [5,13,17,29,37,53,61,89] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found30 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 30 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,53,61,89]) (single := 52) (word := wordAtPacked (treePackedData 30))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks30
  · decide +kernel

private theorem checks31 :
    (treeCheckChunks (wordAtPacked (treePackedData 31)) 1 [5,13,17,29,61,89,97,173] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found31 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 31 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,61,89,97,173]) (single := 14) (word := wordAtPacked (treePackedData 31))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks31
  · decide +kernel

private theorem checks32 :
    (treeCheckChunks (wordAtPacked (treePackedData 32)) 1 [5,13,17,37,41,53,101,113] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found32 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 32 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,37,41,53,101,113]) (single := 76) (word := wordAtPacked (treePackedData 32))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks32
  · decide +kernel

private theorem checks33 :
    (treeCheckChunks (wordAtPacked (treePackedData 33)) 2 [5,13,17,29,37,41,53,97,137] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found33 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 33 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,97,137]) (single := 12) (word := wordAtPacked (treePackedData 33))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks33
  · decide +kernel

private theorem checks34 :
    (treeCheckChunks (wordAtPacked (treePackedData 34)) 1 [5,13,17,29,37,41,97,149] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found34 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 34 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,97,149]) (single := 52) (word := wordAtPacked (treePackedData 34))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks34
  · decide +kernel

private theorem checks35 :
    (treeCheckChunks (wordAtPacked (treePackedData 35)) 1 [5,17,29,89,97,101,109,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found35 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 35 := by
  apply using_tree_certificate (p := 3) (ps := [5,17,29,89,97,101,109,157]) (single := 3) (word := wordAtPacked (treePackedData 35))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks35
  · decide +kernel

private theorem checks36 :
    (treeCheckChunks (wordAtPacked (treePackedData 36)) 1 [5,13,17,29,41,53,101,109] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found36 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 36 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,41,53,101,109]) (single := 57) (word := wordAtPacked (treePackedData 36))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks36
  · decide +kernel

private theorem checks37 :
    (treeCheckChunks (wordAtPacked (treePackedData 37)) 2 [5,13,17,29,37,41,89,97,109] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found37 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 37 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,89,97,109]) (single := 6) (word := wordAtPacked (treePackedData 37))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks37
  · decide +kernel

private theorem checks38 :
    (treeCheckChunks (wordAtPacked (treePackedData 38)) 2 [5,13,17,29,37,41,53,89,97] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found38 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 38 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,89,97]) (single := 71) (word := wordAtPacked (treePackedData 38))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks38
  · decide +kernel

private theorem checks39 :
    (treeCheckChunks (wordAtPacked (treePackedData 39)) 2 [5,13,17,29,41,53,73,97,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found39 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 39 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,41,53,73,97,157]) (single := 12) (word := wordAtPacked (treePackedData 39))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks39
  · decide +kernel

private theorem checks40 :
    (treeCheckChunks (wordAtPacked (treePackedData 40)) 2 [5,13,17,29,37,41,61,89,137] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found40 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 40 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,61,89,137]) (single := 71) (word := wordAtPacked (treePackedData 40))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks40
  · decide +kernel

private theorem checks41 :
    (treeCheckChunks (wordAtPacked (treePackedData 41)) 2 [5,13,17,29,37,41,61,101,113] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found41 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 41 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,61,101,113]) (single := 15) (word := wordAtPacked (treePackedData 41))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks41
  · decide +kernel

private theorem checks42 :
    (treeCheckChunks (wordAtPacked (treePackedData 42)) 2 [5,13,17,29,37,41,53,73,113] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found42 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 42 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,73,113]) (single := 75) (word := wordAtPacked (treePackedData 42))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks42
  · decide +kernel

private theorem checks43 :
    (treeCheckChunks (wordAtPacked (treePackedData 43)) 2 [5,13,17,29,41,73,109,113,137] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found43 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 43 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,41,73,109,113,137]) (single := 7) (word := wordAtPacked (treePackedData 43))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks43
  · decide +kernel

private theorem checks44 :
    (treeCheckChunks (wordAtPacked (treePackedData 44)) 2 [5,13,17,29,37,41,61,89,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found44 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 44 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,61,89,157]) (single := 68) (word := wordAtPacked (treePackedData 44))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks44
  · decide +kernel

private theorem checks45 :
    (treeCheckChunks (wordAtPacked (treePackedData 45)) 2 [5,13,29,37,53,61,97,137,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found45 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 45 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,29,37,53,61,97,137,157]) (single := 14) (word := wordAtPacked (treePackedData 45))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks45
  · decide +kernel

private theorem checks46 :
    (treeCheckChunks (wordAtPacked (treePackedData 46)) 2 [13,17,29,37,41,53,61,89,109] 5 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found46 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 46 := by
  apply using_tree_certificate (p := 5) (ps := [13,17,29,37,41,53,61,89,109]) (single := 54) (word := wordAtPacked (treePackedData 46))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks46
  · decide +kernel

private theorem checks47 :
    (treeCheckChunks (wordAtPacked (treePackedData 47)) 3 [5,13,17,29,37,41,53,61,89,113] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found47 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 47 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,89,113]) (single := 3) (word := wordAtPacked (treePackedData 47))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks47
  · decide +kernel

private theorem checks48 :
    (treeCheckChunks (wordAtPacked (treePackedData 48)) 3 [5,13,17,29,37,41,53,61,97,109] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found48 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 48 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,97,109]) (single := 56) (word := wordAtPacked (treePackedData 48))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks48
  · decide +kernel

private theorem checks49 :
    (treeCheckChunks (wordAtPacked (treePackedData 49)) 3 [5,13,17,29,37,53,61,89,97,101] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found49 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 49 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,53,61,89,97,101]) (single := 6) (word := wordAtPacked (treePackedData 49))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks49
  · decide +kernel

private theorem checks50 :
    (treeCheckChunks (wordAtPacked (treePackedData 50)) 3 [5,13,17,29,37,41,53,61,73,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found50 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 50 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,73,157]) (single := 57) (word := wordAtPacked (treePackedData 50))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks50
  · decide +kernel

private theorem checks51 :
    (treeCheckChunks (wordAtPacked (treePackedData 51)) 3 [5,13,17,29,37,41,61,89,97,113] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found51 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 51 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,61,89,97,113]) (single := 11) (word := wordAtPacked (treePackedData 51))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks51
  · decide +kernel

private theorem checks52 :
    (treeCheckChunks (wordAtPacked (treePackedData 52)) 3 [5,13,17,29,37,41,53,61,109,137] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found52 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 52 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,109,137]) (single := 52) (word := wordAtPacked (treePackedData 52))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks52
  · decide +kernel

private theorem checks53 :
    (treeCheckChunks (wordAtPacked (treePackedData 53)) 3 [5,13,17,29,37,41,53,61,101,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found53 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 53 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,101,157]) (single := 3) (word := wordAtPacked (treePackedData 53))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks53
  · decide +kernel

private theorem checks54 :
    (treeCheckChunks (wordAtPacked (treePackedData 54)) 3 [5,13,17,29,37,41,53,61,101,113] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found54 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 54 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,101,113]) (single := 56) (word := wordAtPacked (treePackedData 54))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks54
  · decide +kernel

private theorem checks55 :
    (treeCheckChunks (wordAtPacked (treePackedData 55)) 3 [5,13,17,29,37,53,89,113,137,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found55 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 55 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,53,89,113,137,157]) (single := 3) (word := wordAtPacked (treePackedData 55))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks55
  · decide +kernel

private theorem checks56 :
    (treeCheckChunks (wordAtPacked (treePackedData 56)) 3 [5,13,17,29,41,53,61,89,109,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found56 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 56 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,41,53,61,89,109,157]) (single := 66) (word := wordAtPacked (treePackedData 56))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks56
  · decide +kernel

private theorem checks57 :
    (treeCheckChunks (wordAtPacked (treePackedData 57)) 3 [5,13,17,29,37,41,53,97,109,149] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found57 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 57 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,97,109,149]) (single := 7) (word := wordAtPacked (treePackedData 57))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks57
  · decide +kernel

private theorem checks58 :
    (treeCheckChunks (wordAtPacked (treePackedData 58)) 3 [5,13,17,29,37,41,53,61,89,101] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found58 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 58 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,89,101]) (single := 52) (word := wordAtPacked (treePackedData 58))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks58
  · decide +kernel

private theorem checks59 :
    (treeCheckChunks (wordAtPacked (treePackedData 59)) 3 [5,13,17,37,41,53,73,89,109,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found59 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 59 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,37,41,53,73,89,109,157]) (single := 15) (word := wordAtPacked (treePackedData 59))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks59
  · decide +kernel

private theorem checks60 :
    (treeCheckChunks (wordAtPacked (treePackedData 60)) 3 [5,13,17,29,37,53,61,113,137,149] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found60 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 60 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,53,61,113,137,149]) (single := 60) (word := wordAtPacked (treePackedData 60))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks60
  · decide +kernel

private theorem checks61 :
    (treeCheckChunks (wordAtPacked (treePackedData 61)) 3 [5,13,17,29,41,61,89,97,101,173] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found61 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 61 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,41,61,89,97,101,173]) (single := 6) (word := wordAtPacked (treePackedData 61))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks61
  · decide +kernel

private theorem checks62 :
    (treeCheckChunks (wordAtPacked (treePackedData 62)) 3 [5,13,17,29,37,53,61,89,109,149] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found62 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 62 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,53,61,89,109,149]) (single := 52) (word := wordAtPacked (treePackedData 62))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks62
  · decide +kernel

private theorem checks63 :
    (treeCheckChunks (wordAtPacked (treePackedData 63)) 3 [5,13,17,29,37,41,73,109,137,149] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found63 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 63 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,73,109,137,149]) (single := 12) (word := wordAtPacked (treePackedData 63))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks63
  · decide +kernel

private theorem checks64 :
    (treeCheckChunks (wordAtPacked (treePackedData 64)) 3 [5,13,17,29,37,41,53,97,113,137] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found64 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 64 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,97,113,137]) (single := 63) (word := wordAtPacked (treePackedData 64))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks64
  · decide +kernel

private theorem checks65 :
    (treeCheckChunks (wordAtPacked (treePackedData 65)) 3 [5,13,17,29,37,101,109,113,137,173] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found65 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 65 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,101,109,113,137,173]) (single := 6) (word := wordAtPacked (treePackedData 65))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks65
  · decide +kernel

private theorem checks66 :
    (treeCheckChunks (wordAtPacked (treePackedData 66)) 3 [5,13,17,29,41,53,61,73,89,109] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found66 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 66 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,41,53,61,73,89,109]) (single := 74) (word := wordAtPacked (treePackedData 66))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks66
  · decide +kernel

private theorem checks67 :
    (treeCheckChunks (wordAtPacked (treePackedData 67)) 3 [5,13,17,29,41,53,61,89,97,109] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found67 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 67 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,41,53,61,89,97,109]) (single := 3) (word := wordAtPacked (treePackedData 67))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks67
  · decide +kernel

private theorem checks68 :
    (treeCheckChunks (wordAtPacked (treePackedData 68)) 3 [5,13,17,29,37,41,53,61,89,97] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found68 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 68 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,89,97]) (single := 84) (word := wordAtPacked (treePackedData 68))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks68
  · decide +kernel

private theorem checks69 :
    (treeCheckChunks (wordAtPacked (treePackedData 69)) 4 [5,13,17,29,37,53,61,73,101,109,113] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found69 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 69 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,53,61,73,101,109,113]) (single := 15) (word := wordAtPacked (treePackedData 69))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks69
  · decide +kernel

private theorem checks70 :
    (treeCheckChunks (wordAtPacked (treePackedData 70)) 4 [5,13,17,29,37,41,53,61,73,109,113] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found70 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 70 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,73,109,113]) (single := 60) (word := wordAtPacked (treePackedData 70))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks70
  · decide +kernel

private theorem checks71 :
    (treeCheckChunks (wordAtPacked (treePackedData 71)) 4 [5,13,17,29,37,41,53,73,89,97,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found71 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 71 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,73,89,97,157]) (single := 7) (word := wordAtPacked (treePackedData 71))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks71
  · decide +kernel

private theorem checks72 :
    (treeCheckChunks (wordAtPacked (treePackedData 72)) 4 [5,13,17,29,37,41,53,61,73,89,109] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found72 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 72 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,73,89,109]) (single := 61) (word := wordAtPacked (treePackedData 72))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks72
  · decide +kernel

private theorem checks73 :
    (treeCheckChunks (wordAtPacked (treePackedData 73)) 4 [5,13,17,29,37,41,53,61,89,97,137] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found73 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 73 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,89,97,137]) (single := 3) (word := wordAtPacked (treePackedData 73))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks73
  · decide +kernel

private theorem checks74 :
    (treeCheckChunks (wordAtPacked (treePackedData 74)) 4 [5,13,17,29,37,41,53,73,89,97,137] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found74 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 74 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,73,89,97,137]) (single := 91) (word := wordAtPacked (treePackedData 74))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks74
  · decide +kernel

private theorem checks75 :
    (treeCheckChunks (wordAtPacked (treePackedData 75)) 4 [5,13,17,29,37,41,53,61,73,101,113] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found75 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 75 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,73,101,113]) (single := 19) (word := wordAtPacked (treePackedData 75))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks75
  · decide +kernel

private theorem checks76 :
    (treeCheckChunks (wordAtPacked (treePackedData 76)) 4 [5,13,17,29,37,41,53,61,73,89,97] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found76 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 76 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,73,89,97]) (single := 69) (word := wordAtPacked (treePackedData 76))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks76
  · decide +kernel

private theorem checks77 :
    (treeCheckChunks (wordAtPacked (treePackedData 77)) 4 [5,13,17,29,37,41,53,89,97,101,109] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found77 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 77 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,89,97,101,109]) (single := 6) (word := wordAtPacked (treePackedData 77))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks77
  · decide +kernel

private theorem checks78 :
    (treeCheckChunks (wordAtPacked (treePackedData 78)) 4 [5,13,17,29,37,41,53,61,73,149,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found78 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 78 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,73,149,157]) (single := 52) (word := wordAtPacked (treePackedData 78))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks78
  · decide +kernel

private theorem checks79 :
    (treeCheckChunks (wordAtPacked (treePackedData 79)) 4 [5,13,17,29,37,41,53,61,97,101,109] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found79 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 79 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,97,101,109]) (single := 6) (word := wordAtPacked (treePackedData 79))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks79
  · decide +kernel

private theorem checks80 :
    (treeCheckChunks (wordAtPacked (treePackedData 80)) 4 [5,13,17,29,37,41,53,89,101,137,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found80 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 80 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,89,101,137,157]) (single := 52) (word := wordAtPacked (treePackedData 80))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks80
  · decide +kernel

private theorem checks81 :
    (treeCheckChunks (wordAtPacked (treePackedData 81)) 4 [5,13,17,29,37,53,61,89,101,109,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found81 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 81 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,53,61,89,101,109,157]) (single := 3) (word := wordAtPacked (treePackedData 81))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks81
  · decide +kernel

private theorem checks82 :
    (treeCheckChunks (wordAtPacked (treePackedData 82)) 4 [5,13,17,29,37,41,53,73,97,109,137] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found82 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 82 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,73,97,109,137]) (single := 56) (word := wordAtPacked (treePackedData 82))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks82
  · decide +kernel

private theorem checks83 :
    (treeCheckChunks (wordAtPacked (treePackedData 83)) 4 [5,13,17,29,37,53,61,73,89,101,109] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found83 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 83 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,53,61,73,89,101,109]) (single := 15) (word := wordAtPacked (treePackedData 83))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks83
  · decide +kernel

private theorem checks84 :
    (treeCheckChunks (wordAtPacked (treePackedData 84)) 4 [5,13,17,29,37,41,53,61,97,109,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found84 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 84 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,97,109,157]) (single := 52) (word := wordAtPacked (treePackedData 84))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks84
  · decide +kernel

private theorem checks85 :
    (treeCheckChunks (wordAtPacked (treePackedData 85)) 4 [5,13,17,29,37,41,73,89,109,137,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found85 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 85 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,73,89,109,137,157]) (single := 3) (word := wordAtPacked (treePackedData 85))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks85
  · decide +kernel

private theorem checks86 :
    (treeCheckChunks (wordAtPacked (treePackedData 86)) 4 [5,13,17,29,37,41,53,61,97,137,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found86 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 86 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,97,137,157]) (single := 52) (word := wordAtPacked (treePackedData 86))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks86
  · decide +kernel

private theorem checks87 :
    (treeCheckChunks (wordAtPacked (treePackedData 87)) 4 [5,13,17,29,37,41,53,73,89,97,109] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found87 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 87 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,73,89,97,109]) (single := 3) (word := wordAtPacked (treePackedData 87))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks87
  · decide +kernel

private theorem checks88 :
    (treeCheckChunks (wordAtPacked (treePackedData 88)) 4 [5,13,17,29,37,41,53,61,73,97,109] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found88 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 88 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,73,97,109]) (single := 66) (word := wordAtPacked (treePackedData 88))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks88
  · decide +kernel

private theorem checks89 :
    (treeCheckChunks (wordAtPacked (treePackedData 89)) 4 [5,13,17,29,37,41,53,89,97,101,113] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found89 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 89 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,89,97,101,113]) (single := 14) (word := wordAtPacked (treePackedData 89))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks89
  · decide +kernel

private theorem checks90 :
    (treeCheckChunks (wordAtPacked (treePackedData 90)) 4 [5,13,17,29,37,41,53,73,97,149,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found90 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 90 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,73,97,149,157]) (single := 52) (word := wordAtPacked (treePackedData 90))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks90
  · decide +kernel

private theorem checks91 :
    (treeCheckChunks (wordAtPacked (treePackedData 91)) 5 [5,13,17,29,37,41,53,61,73,89,137,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found91 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 91 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,73,89,137,157]) (single := 3) (word := wordAtPacked (treePackedData 91))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks91
  · decide +kernel

private theorem checks92 :
    (treeCheckChunks (wordAtPacked (treePackedData 92)) 4 [5,13,17,37,41,53,73,97,109,137,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found92 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 92 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,37,41,53,73,97,109,137,157]) (single := 71) (word := wordAtPacked (treePackedData 92))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks92
  · decide +kernel

private theorem checks93 :
    (treeCheckChunks (wordAtPacked (treePackedData 93)) 5 [5,13,17,29,37,41,53,61,101,109,113,137] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found93 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 93 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,101,109,113,137]) (single := 3) (word := wordAtPacked (treePackedData 93))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks93
  · decide +kernel

private theorem checks94 :
    (treeCheckChunks (wordAtPacked (treePackedData 94)) 4 [5,13,17,29,37,41,53,61,101,113,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found94 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 94 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,101,113,157]) (single := 61) (word := wordAtPacked (treePackedData 94))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks94
  · decide +kernel

private theorem checks95 :
    (treeCheckChunks (wordAtPacked (treePackedData 95)) 4 [5,13,17,29,37,61,97,101,113,137,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found95 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 95 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,61,97,101,113,137,157]) (single := 3) (word := wordAtPacked (treePackedData 95))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks95
  · decide +kernel

private theorem checks96 :
    (treeCheckChunks (wordAtPacked (treePackedData 96)) 4 [5,13,17,29,37,41,61,89,101,109,149] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found96 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 96 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,61,89,101,109,149]) (single := 52) (word := wordAtPacked (treePackedData 96))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks96
  · decide +kernel

private theorem checks97 :
    (treeCheckChunks (wordAtPacked (treePackedData 97)) 5 [5,13,17,29,37,41,53,73,89,101,113,137] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found97 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 97 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,73,89,101,113,137]) (single := 3) (word := wordAtPacked (treePackedData 97))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks97
  · decide +kernel

private theorem checks98 :
    (treeCheckChunks (wordAtPacked (treePackedData 98)) 4 [5,13,17,29,37,61,97,101,109,113,157] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found98 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 98 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,61,97,101,109,113,157]) (single := 52) (word := wordAtPacked (treePackedData 98))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks98
  · decide +kernel

private theorem checks99 :
    (treeCheckChunks (wordAtPacked (treePackedData 99)) 4 [5,13,17,29,37,53,73,89,109,157,173] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found99 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 99 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,53,73,89,109,157,173]) (single := 15) (word := wordAtPacked (treePackedData 99))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks99
  · decide +kernel

private theorem checks100 :
    (treeCheckChunks (wordAtPacked (treePackedData 100)) 5 [5,13,17,29,37,41,53,61,73,97,101,109] 3 1 0).all id = true := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem found100 : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a328416.numSol k = 100 := by
  apply using_tree_certificate (p := 3) (ps := [5,13,17,29,37,41,53,61,73,97,101,109]) (single := 97) (word := wordAtPacked (treePackedData 100))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simpa only [treeCheckChunks_all] using checks100
  · decide +kernel

end UnitCounts

theorem OMA.solution : OMA.R_oeis_a328416_R1.H1 := by
  intro n hn
  interval_cases n
  · exact UnitCounts.found0
  · exact ⟨4, by decide, UnitCounts.count_one⟩
  · exact UnitCounts.found2
  · exact UnitCounts.found3
  · exact UnitCounts.found4
  · exact UnitCounts.found5
  · exact UnitCounts.found6
  · exact UnitCounts.found7
  · exact UnitCounts.found8
  · exact UnitCounts.found9
  · exact UnitCounts.found10
  · exact UnitCounts.found11
  · exact UnitCounts.found12
  · exact UnitCounts.found13
  · exact UnitCounts.found14
  · exact UnitCounts.found15
  · exact UnitCounts.found16
  · exact UnitCounts.found17
  · exact UnitCounts.found18
  · exact UnitCounts.found19
  · exact UnitCounts.found20
  · exact UnitCounts.found21
  · exact UnitCounts.found22
  · exact UnitCounts.found23
  · exact UnitCounts.found24
  · exact UnitCounts.found25
  · exact UnitCounts.found26
  · exact UnitCounts.found27
  · exact UnitCounts.found28
  · exact UnitCounts.found29
  · exact UnitCounts.found30
  · exact UnitCounts.found31
  · exact UnitCounts.found32
  · exact UnitCounts.found33
  · exact UnitCounts.found34
  · exact UnitCounts.found35
  · exact UnitCounts.found36
  · exact UnitCounts.found37
  · exact UnitCounts.found38
  · exact UnitCounts.found39
  · exact UnitCounts.found40
  · exact UnitCounts.found41
  · exact UnitCounts.found42
  · exact UnitCounts.found43
  · exact UnitCounts.found44
  · exact UnitCounts.found45
  · exact UnitCounts.found46
  · exact UnitCounts.found47
  · exact UnitCounts.found48
  · exact UnitCounts.found49
  · exact UnitCounts.found50
  · exact UnitCounts.found51
  · exact UnitCounts.found52
  · exact UnitCounts.found53
  · exact UnitCounts.found54
  · exact UnitCounts.found55
  · exact UnitCounts.found56
  · exact UnitCounts.found57
  · exact UnitCounts.found58
  · exact UnitCounts.found59
  · exact UnitCounts.found60
  · exact UnitCounts.found61
  · exact UnitCounts.found62
  · exact UnitCounts.found63
  · exact UnitCounts.found64
  · exact UnitCounts.found65
  · exact UnitCounts.found66
  · exact UnitCounts.found67
  · exact UnitCounts.found68
  · exact UnitCounts.found69
  · exact UnitCounts.found70
  · exact UnitCounts.found71
  · exact UnitCounts.found72
  · exact UnitCounts.found73
  · exact UnitCounts.found74
  · exact UnitCounts.found75
  · exact UnitCounts.found76
  · exact UnitCounts.found77
  · exact UnitCounts.found78
  · exact UnitCounts.found79
  · exact UnitCounts.found80
  · exact UnitCounts.found81
  · exact UnitCounts.found82
  · exact UnitCounts.found83
  · exact UnitCounts.found84
  · exact UnitCounts.found85
  · exact UnitCounts.found86
  · exact UnitCounts.found87
  · exact UnitCounts.found88
  · exact UnitCounts.found89
  · exact UnitCounts.found90
  · exact UnitCounts.found91
  · exact UnitCounts.found92
  · exact UnitCounts.found93
  · exact UnitCounts.found94
  · exact UnitCounts.found95
  · exact UnitCounts.found96
  · exact UnitCounts.found97
  · exact UnitCounts.found98
  · exact UnitCounts.found99
  · exact UnitCounts.found100

