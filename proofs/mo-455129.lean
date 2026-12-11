import OMAStatements.S_mo_455129
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Proof of MathOverflow 455129: Geometrizing Saturation Construction

We prove all five parts of `OMA.S_mo_455129.main`:
1. Uniqueness of `I = f⁻¹(J)` and the universal forward inclusion `I^m ≤ f⁻¹(J^m)`.
2. Exact associated-graded equivalence `(∀ m ≥ 1, I^m = f⁻¹(J^m)) ↔ (∀ m, I^m ⊓ f⁻¹(J^{m+1}) = I^{m+1})`.
3. Krull-intersection obstruction on polynomial rings over a Noetherian domain (`F*` must be injective).
4. Exact Rees / saturation recovery for injective `f : R →+* S` and principal ideal `(a)`.
5. Homogeneous injective counterexample (`x₀², x₁²`) and homogeneous positive example (`x₀x₁, x₁²`)
   with nontrivial saturation over any nontrivial commutative ring `k`.
-/

namespace OMA.P_mo_455129

open MvPolynomial

private theorem part1 (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (J : Ideal S) :
    (∀ I : Ideal R, (∀ m : ℕ, 1 ≤ m → I ^ m = Ideal.comap f (J ^ m)) → I = Ideal.comap f J) ∧
    (∀ m : ℕ, (Ideal.comap f J) ^ m ≤ Ideal.comap f (J ^ m)) := by
  constructor
  · intro I hI
    simpa using hI 1 le_rfl
  · intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ]
      refine Ideal.mul_le.mpr ?_
      intro x hx y hy
      change f (x * y) ∈ J ^ m * J
      rw [map_mul]
      exact Ideal.mul_mem_mul (ih hx) hy

private theorem part2 (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (J : Ideal S) :
    let I := Ideal.comap f J
    (∀ m : ℕ, 1 ≤ m → I ^ m = Ideal.comap f (J ^ m)) ↔
      (∀ m : ℕ, I ^ m ⊓ Ideal.comap f (J ^ (m + 1)) = I ^ (m + 1)) := by
  intro I
  constructor
  · intro h m
    rw [← h (m + 1) (Nat.succ_le_succ (Nat.zero_le m))]
    exact inf_eq_right.mpr (Ideal.pow_le_pow_right (Nat.le_succ m))
  · intro h
    have h_all : ∀ m : ℕ, I ^ m = Ideal.comap f (J ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        apply le_antisymm ((part1 R S f J).2 (m + 1))
        intro x hx
        have hxm : x ∈ I ^ m := by
          rw [ih]
          exact Ideal.pow_le_pow_right (Nat.le_succ m) hx
        rw [← h m]
        exact ⟨hxm, hx⟩
    intro m _
    exact h_all m

private theorem part3 (k : Type) [CommRing k] [IsDomain k] [IsNoetherianRing k]
    (r n : ℕ) (hn : 0 < n) (J : Fin r → MvPolynomial (Fin n) k) :
    let F : MvPolynomial (Fin r) k →+* MvPolynomial (Fin n) k := (MvPolynomial.aeval J).toRingHom
    let x1 : MvPolynomial (Fin n) k := MvPolynomial.X ⟨0, hn⟩
    (∃ I : Ideal (MvPolynomial (Fin r) k),
        ∀ m : ℕ, 1 ≤ m → I ^ m = Ideal.comap F ((Ideal.span {x1}) ^ m)) →
      Function.Injective F := by
  intro F x1 ⟨I, hI⟩
  have hI1 : I = Ideal.comap F (Ideal.span {x1}) := (part1 _ _ F _).1 I hI
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin r) k) ∈ I := by
      rw [htop]
      trivial
    rw [hI1] at h1
    change F 1 ∈ Ideal.span {x1} at h1
    rw [map_one, Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨q, hq⟩
    have hev := congrArg (MvPolynomial.eval (0 : Fin n → k)) hq
    simp only [x1, map_one, map_mul, eval_X, Pi.zero_apply, zero_mul] at hev
    exact one_ne_zero hev
  have h_inf : ⨅ m : ℕ, I ^ m = ⊥ := Ideal.iInf_pow_eq_bot_of_isDomain I hI_ne_top
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hp_mem : p ∈ ⨅ m : ℕ, I ^ m := by
    rw [Ideal.mem_iInf]
    intro m
    cases m with
    | zero => simp
    | succ m =>
      rw [hI (m + 1) (Nat.succ_le_succ (Nat.zero_le m))]
      change F p ∈ (Ideal.span {x1}) ^ (m + 1)
      rw [hp]
      exact zero_mem _
  rw [h_inf] at hp_mem
  exact Ideal.mem_bot.mp hp_mem

private theorem part4 (R S : Type) [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (a : S) :
    let I := Ideal.comap f (Ideal.span {a})
    ((∀ m : ℕ, 1 ≤ m → I ^ m = Ideal.comap f ((Ideal.span {a}) ^ m)) ↔
      (∀ (m : ℕ) (s : S), (∃ p : R, f p = a ^ m * s) → (∃ p ∈ I ^ m, f p = a ^ m * s))) ∧
    ((∀ m : ℕ, 1 ≤ m → I ^ m = Ideal.comap f ((Ideal.span {a}) ^ m)) →
      ∀ s : S, (∃ (m : ℕ) (p : R), f p = a ^ m * s) ↔
        (∃ (m : ℕ) (p : R), p ∈ I ^ m ∧ f p = a ^ m * s)) := by
  intro I
  have hiff :
      (∀ m : ℕ, 1 ≤ m → I ^ m = Ideal.comap f ((Ideal.span {a}) ^ m)) ↔
        (∀ (m : ℕ) (s : S), (∃ p : R, f p = a ^ m * s) → (∃ p ∈ I ^ m, f p = a ^ m * s)) := by
    constructor
    · intro h m s ⟨p, hp⟩
      refine ⟨p, ?_, hp⟩
      cases m with
      | zero => simp
      | succ m =>
        rw [h (m + 1) (Nat.succ_le_succ (Nat.zero_le m))]
        change f p ∈ (Ideal.span {a}) ^ (m + 1)
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hp]
        exact dvd_mul_right _ _
    · intro h m hm
      apply le_antisymm ((part1 R S f _).2 m)
      intro p hp
      change f p ∈ (Ideal.span {a}) ^ m at hp
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hp
      rcases hp with ⟨s, hs⟩
      rcases h m s ⟨p, hs⟩ with ⟨q, hqI, hqf⟩
      have hqp : q = p := hf (hqf.trans hs.symm)
      exact hqp ▸ hqI
  refine ⟨hiff, ?_⟩
  intro h s
  constructor
  · rintro ⟨m, p, hp⟩
    rcases (hiff.mp h) m s ⟨p, hp⟩ with ⟨q, hqI, hqf⟩
    exact ⟨m, q, hqI, hqf⟩
  · rintro ⟨m, p, _, hp⟩
    exact ⟨m, p, hp⟩

private lemma fin2_finsupp_eq (d : Fin 2 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
  ext i
  fin_cases i <;> simp

private lemma monomial_fin2 {k : Type} [CommRing k] (d : Fin 2 →₀ ℕ) (c : k) :
    MvPolynomial.monomial d c =
      MvPolynomial.C c * (MvPolynomial.X (0 : Fin 2)) ^ (d 0) * (MvPolynomial.X (1 : Fin 2)) ^ (d 1) := by
  have h1 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ (d 0) =
      MvPolynomial.monomial (Finsupp.single 0 (d 0)) 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  have h2 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ (d 1) =
      MvPolynomial.monomial (Finsupp.single 1 (d 1)) 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1, h2, ← MvPolynomial.monomial_zero', MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
    zero_add, mul_one, mul_one, ← fin2_finsupp_eq d]

private noncomputable def phiBad (d : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (2 * d 0) + Finsupp.single 1 (2 * d 1)

private lemma phiBad_injective : Function.Injective phiBad := by
  intro d₁ d₂ h
  have h0 : 2 * d₁ 0 = 2 * d₂ 0 := by
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simpa [phiBad] using this
  have h1 : 2 * d₁ 1 = 2 * d₂ 1 := by
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simpa [phiBad] using this
  ext i
  fin_cases i <;> (dsimp; omega)

private noncomputable def phiGood (d : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (d 0) + Finsupp.single 1 (d 0 + 2 * d 1)

private lemma phiGood_injective : Function.Injective phiGood := by
  intro d₁ d₂ h
  have h0 : d₁ 0 = d₂ 0 := by
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simpa [phiGood] using this
  have h1 : d₁ 0 + 2 * d₁ 1 = d₂ 0 + 2 * d₂ 1 := by
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simpa [phiGood] using this
  ext i
  fin_cases i <;> (dsimp; omega)

private lemma coeff_X0_pow_mul_eq_zero {k : Type} [CommRing k]
    (m : ℕ) (Q : MvPolynomial (Fin 2) k) (e : Fin 2 →₀ ℕ) (he : e 0 < m) :
    MvPolynomial.coeff e ((MvPolynomial.X (0 : Fin 2)) ^ m * Q) = 0 := by
  induction Q using MvPolynomial.induction_on' with
  | monomial d c =>
    have hx : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ m =
        MvPolynomial.monomial (Finsupp.single 0 m) 1 := by
      rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hx, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]
    rw [if_neg]
    intro h
    have h0 : m + d 0 = e 0 := by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simpa using this
    omega
  | add p q ihp ihq =>
    rw [mul_add, MvPolynomial.coeff_add, ihp, ihq, add_zero]

private lemma X0_pow_dvd_of_coeff_eq_zero {k : Type} [CommRing k]
    (m : ℕ) (P : MvPolynomial (Fin 2) k) (hP : ∀ d : Fin 2 →₀ ℕ, d 0 < m → MvPolynomial.coeff d P = 0) :
    (MvPolynomial.X (0 : Fin 2)) ^ m ∣ P := by
  rw [P.as_sum]
  refine Finset.dvd_sum ?_
  intro d hd
  have hge : m ≤ d 0 := by
    by_contra hlt
    exact (MvPolynomial.mem_support_iff.mp hd) (hP d (Nat.lt_of_not_ge hlt))
  refine ⟨MvPolynomial.monomial (Finsupp.single 0 (d 0 - m) + Finsupp.single 1 (d 1)) (MvPolynomial.coeff d P), ?_⟩
  have hx : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ m =
      MvPolynomial.monomial (Finsupp.single 0 m) 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hx, MvPolynomial.monomial_mul, one_mul]
  congr 2
  apply Finsupp.ext
  intro i
  fin_cases i
  · dsimp; simp; omega
  · dsimp; simp

private theorem part5 (k : Type) [CommRing k] [Nontrivial k] :
    let x0 : MvPolynomial (Fin 2) k := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 2) k := MvPolynomial.X 1
    let Jbad : Fin 2 → MvPolynomial (Fin 2) k := ![x0 ^ 2, x1 ^ 2]
    let Fbad : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) k := (MvPolynomial.aeval Jbad).toRingHom
    let Jgood : Fin 2 → MvPolynomial (Fin 2) k := ![x0 * x1, x1 ^ 2]
    let Fgood : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) k := (MvPolynomial.aeval Jgood).toRingHom
    ((∀ i : Fin 2, (Jbad i).IsHomogeneous 2) ∧
      Function.Injective Fbad ∧
      ¬ ∃ I : Ideal (MvPolynomial (Fin 2) k),
          ∀ m : ℕ, 1 ≤ m → I ^ m = Ideal.comap Fbad ((Ideal.span {x0}) ^ m)) ∧
    ((∀ i : Fin 2, (Jgood i).IsHomogeneous 2) ∧
      Function.Injective Fgood ∧
      (∀ m : ℕ, 1 ≤ m →
        (Ideal.comap Fgood (Ideal.span {x0})) ^ m = Ideal.comap Fgood ((Ideal.span {x0}) ^ m)) ∧
      (x1 ∉ Set.range Fgood) ∧
      (x0 * x1 ∈ Set.range Fgood)) := by
  intro x0 x1 Jbad Fbad Jgood Fgood
  have hFbad_mon : ∀ (d : Fin 2 →₀ ℕ) (c : k),
      Fbad (MvPolynomial.monomial d c) = MvPolynomial.monomial (phiBad d) c := by
    intro d c
    rw [monomial_fin2 d c]
    have hmap : Fbad (MvPolynomial.C c * x0 ^ (d 0) * x1 ^ (d 1)) =
        MvPolynomial.C c * (x0 ^ 2) ^ (d 0) * (x1 ^ 2) ^ (d 1) := by
      simp [Fbad, Jbad, x0, x1]
    rw [hmap, ← pow_mul, ← pow_mul, monomial_fin2 (phiBad d) c]
    simp [phiBad, x0, x1]
  have hFbad_coeff : ∀ (P : MvPolynomial (Fin 2) k) (d : Fin 2 →₀ ℕ),
      MvPolynomial.coeff (phiBad d) (Fbad P) = MvPolynomial.coeff d P := by
    intro P d
    induction P using MvPolynomial.induction_on' with
    | monomial d' c =>
      rw [hFbad_mon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      by_cases h : d' = d
      · subst h; simp
      · have h' : phiBad d' ≠ phiBad d := fun heq => h (phiBad_injective heq)
        simp [h, h']
    | add p q ihp ihq =>
      rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, ihp, ihq]
  have hFbad_inj : Function.Injective Fbad := by
    intro P Q hPQ
    ext d
    rw [← hFbad_coeff P d, ← hFbad_coeff Q d, hPQ]
  have hFgood_mon : ∀ (d : Fin 2 →₀ ℕ) (c : k),
      Fgood (MvPolynomial.monomial d c) = MvPolynomial.monomial (phiGood d) c := by
    intro d c
    rw [monomial_fin2 d c]
    have hmap : Fgood (MvPolynomial.C c * x0 ^ (d 0) * x1 ^ (d 1)) =
        MvPolynomial.C c * (x0 * x1) ^ (d 0) * (x1 ^ 2) ^ (d 1) := by
      simp [Fgood, Jgood, x0, x1]
    rw [hmap, mul_pow, ← pow_mul, monomial_fin2 (phiGood d) c]
    have hpow : MvPolynomial.C c * (x0 ^ (d 0) * x1 ^ (d 0)) * x1 ^ (2 * d 1) =
        MvPolynomial.C c * x0 ^ (d 0) * x1 ^ (d 0 + 2 * d 1) := by
      rw [pow_add]
      ring
    simpa [phiGood, x0, x1] using hpow
  have hFgood_coeff : ∀ (P : MvPolynomial (Fin 2) k) (d : Fin 2 →₀ ℕ),
      MvPolynomial.coeff (phiGood d) (Fgood P) = MvPolynomial.coeff d P := by
    intro P d
    induction P using MvPolynomial.induction_on' with
    | monomial d' c =>
      rw [hFgood_mon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      by_cases h : d' = d
      · subst h; simp
      · have h' : phiGood d' ≠ phiGood d := fun heq => h (phiGood_injective heq)
        simp [h, h']
    | add p q ihp ihq =>
      rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, ihp, ihq]
  have hFgood_coeff_out : ∀ (P : MvPolynomial (Fin 2) k) (e : Fin 2 →₀ ℕ),
      (∀ d : Fin 2 →₀ ℕ, phiGood d ≠ e) → MvPolynomial.coeff e (Fgood P) = 0 := by
    intro P e he
    induction P using MvPolynomial.induction_on' with
    | monomial d' c =>
      rw [hFgood_mon, MvPolynomial.coeff_monomial, if_neg (he d')]
    | add p q ihp ihq =>
      rw [map_add, MvPolynomial.coeff_add, ihp, ihq, add_zero]
  have hFgood_inj : Function.Injective Fgood := by
    intro P Q hPQ
    ext d
    rw [← hFgood_coeff P d, ← hFgood_coeff Q d, hPQ]
  refine ⟨⟨?_, hFbad_inj, ?_⟩, ⟨?_, hFgood_inj, ?_, ?_, ?_⟩⟩
  · intro i
    fin_cases i
    · simpa [Jbad, x0] using (MvPolynomial.isHomogeneous_X k (0 : Fin 2)).pow 2
    · simpa [Jbad, x1] using (MvPolynomial.isHomogeneous_X k (1 : Fin 2)).pow 2
  · rintro ⟨I, hI⟩
    have hI1 : I = Ideal.comap Fbad (Ideal.span {x0}) := (part1 _ _ Fbad _).1 I hI
    have hI_le : I ≤ Ideal.span {x0} := by
      intro P hP
      rw [hI1] at hP
      change Fbad P ∈ Ideal.span {x0} at hP
      rw [Ideal.mem_span_singleton] at hP ⊢
      rcases hP with ⟨Q, hQ⟩
      have h1 : x0 ^ 1 ∣ P := by
        apply X0_pow_dvd_of_coeff_eq_zero 1 P
        intro d hd
        have hd0 : d 0 = 0 := Nat.lt_one_iff.mp hd
        have hphi0 : phiBad d 0 < 1 := by simp [phiBad, hd0]
        rw [← hFbad_coeff P d, hQ]
        simpa [x0] using coeff_X0_pow_mul_eq_zero 1 Q (phiBad d) hphi0
      simpa using h1
    have hI2_le : I ^ 2 ≤ Ideal.span {x0 ^ 2} := by
      rw [← Ideal.span_singleton_pow, pow_two, pow_two]
      exact Ideal.mul_mono hI_le hI_le
    have hx0_in : x0 ∈ I ^ 2 := by
      rw [hI 2 (by omega)]
      change Fbad x0 ∈ (Ideal.span {x0}) ^ 2
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      have hfx0 : Fbad x0 = x0 ^ 2 := by simp [Fbad, Jbad, x0]
      rw [hfx0]
    have hx0_dvd : x0 ^ 2 ∣ x0 := Ideal.mem_span_singleton.mp (hI2_le hx0_in)
    rcases hx0_dvd with ⟨Q, hQ⟩
    have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1)) hQ
    have hzero : MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1) (x0 ^ 2 * Q) = 0 :=
      coeff_X0_pow_mul_eq_zero 2 Q (Finsupp.single 0 1) (by simp)
    rw [hzero] at hcoeff
    have hone : MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1) x0 = 1 := by
      simp [x0, MvPolynomial.coeff_X]
    rw [hone] at hcoeff
    exact one_ne_zero hcoeff
  · intro i
    fin_cases i
    · simpa [Jgood, x0, x1] using
        (MvPolynomial.isHomogeneous_X k (0 : Fin 2)).mul (MvPolynomial.isHomogeneous_X k (1 : Fin 2))
    · simpa [Jgood, x1] using (MvPolynomial.isHomogeneous_X k (1 : Fin 2)).pow 2
  · have hcomap : ∀ m : ℕ, Ideal.comap Fgood ((Ideal.span {x0}) ^ m) = Ideal.span {x0 ^ m} := by
      intro m
      ext P
      change Fgood P ∈ (Ideal.span {x0}) ^ m ↔ P ∈ Ideal.span {x0 ^ m}
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨Q, hQ⟩
        apply X0_pow_dvd_of_coeff_eq_zero m P
        intro d hd
        have hphi0 : phiGood d 0 < m := by simpa [phiGood] using hd
        rw [← hFgood_coeff P d, hQ]
        exact coeff_X0_pow_mul_eq_zero m Q (phiGood d) hphi0
      · rintro ⟨Q, rfl⟩
        have hfx0 : Fgood x0 = x0 * x1 := by simp [Fgood, Jgood, x0, x1]
        rw [map_mul, map_pow, hfx0, mul_pow]
        exact ⟨x1 ^ m * Fgood Q, by ring⟩
    intro m _
    have h1 : Ideal.comap Fgood (Ideal.span {x0}) = Ideal.span {x0} := by
      simpa using hcomap 1
    rw [h1, hcomap m, Ideal.span_singleton_pow]
  · rintro ⟨P, hP⟩
    have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 1)) hP
    have hzero : MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 1) (Fgood P) = 0 := by
      apply hFgood_coeff_out P (Finsupp.single 1 1)
      intro d hd
      have h0 : d 0 = 0 := by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hd
        simpa [phiGood] using this
      have h1 : d 0 + 2 * d 1 = 1 := by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hd
        simpa [phiGood] using this
      omega
    rw [hzero] at hcoeff
    have hone : MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 1) x1 = 1 := by
      simp [x1, MvPolynomial.coeff_X]
    rw [hone] at hcoeff
    exact zero_ne_one hcoeff
  · refine ⟨x0, ?_⟩
    simp [Fgood, Jgood, x0, x1]

end OMA.P_mo_455129

theorem OMA.solution : type_of% @OMA.S_mo_455129.main :=
  ⟨OMA.P_mo_455129.part1,
   OMA.P_mo_455129.part2,
   OMA.P_mo_455129.part3,
   OMA.P_mo_455129.part4,
   OMA.P_mo_455129.part5⟩
