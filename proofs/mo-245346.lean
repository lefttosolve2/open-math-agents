import OMAStatements.S_mo_245346

open Set Filter Topology

namespace OMA.S_mo_245346

private def rootsAt (n : ℕ) : Set ℂ := {z | z ^ n = 1}
private def latticeAt (n : ℕ) : AddSubgroup ℂ := AddSubgroup.closure (rootsAt n)

private theorem latticeAt_mono {m n : ℕ} (h : m ∣ n) : latticeAt m ≤ latticeAt n := by
  apply AddSubgroup.closure_mono
  obtain ⟨r, rfl⟩ := h
  intro z hz
  change z ^ m = 1 at hz
  show z ^ (m * r) = 1
  rw [pow_mul, hz, one_pow]

private theorem latticeAt_le_rootModule {n : ℕ} (hn : 0 < n) : latticeAt n ≤ rootModule := by
  apply AddSubgroup.closure_mono
  intro z hz
  exact ⟨n, hn, hz⟩

private theorem eventually_mem_lattice (z : rootModule) :
    ∃ n : ℕ, (z : ℂ) ∈ latticeAt n.factorial := by
  have hm : Monotone (fun n : ℕ => latticeAt n.factorial) := fun _ _ h =>
    latticeAt_mono (Nat.factorial_dvd_factorial h)
  refine (AddSubgroup.mem_iSup_of_directed hm.directed_le).mp ?_
  have hle : rootModule ≤ ⨆ n : ℕ, latticeAt n.factorial := by
    apply (AddSubgroup.closure_le _).mpr
    rintro z ⟨n, hn, hz⟩
    have hz' : z ∈ rootsAt n.factorial := by
      obtain ⟨r, hr⟩ := Nat.dvd_factorial hn (le_refl n)
      show z ^ n.factorial = 1
      rw [hr, pow_mul, hz, one_pow]
    exact (le_iSup (fun n : ℕ => latticeAt n.factorial) n) (AddSubgroup.subset_closure hz')
  exact hle z.property

/-- Finite-degree witnesses suffice by compactness of the space of all assignments. -/
private theorem global_of_finite (k : ℕ) (hk : 0 < k)
    (hf : ∀ n : ℕ, 0 < n → ∃ f : latticeAt n →+ ZMod k,
      ∀ z : ℂ, (hz : z ∈ rootsAt n) → f ⟨z, AddSubgroup.subset_closure hz⟩ ≠ 0) :
    ∃ f : rootModule →+ ZMod k, ∀ z : ℂ, (hz : z ∈ rootsOfUnitySet) →
      f ⟨z, AddSubgroup.subset_closure hz⟩ ≠ 0 := by
  classical
  let : NeZero k := ⟨hk.ne'⟩
  let : TopologicalSpace (ZMod k) := ⊥
  let : DiscreteTopology (ZMod k) := ⟨rfl⟩
  let F := rootModule → ZMod k
  let t (n : ℕ) : Set F :=
    {f | f 0 = 0 ∧
      (∀ (x y : rootModule), (x : ℂ) ∈ latticeAt n.factorial → (y : ℂ) ∈ latticeAt n.factorial →
        f (x + y) = f x + f y) ∧
      (∀ z : rootModule, (z : ℂ) ∈ rootsAt n.factorial → f z ≠ 0)}
  have htclosed (n : ℕ) : IsClosed (t n) := by
    have hv (x : rootModule) : Continuous (fun f : F => f x) := continuous_apply x
    have ha : Continuous (fun r : ZMod k × ZMod k => r.1 + r.2) := continuous_of_discreteTopology
    simp only [t, ofPred_and, ofPred_forall]
    refine (isClosed_eq (hv 0) continuous_const).inter ((isClosed_iInter fun x =>
      isClosed_iInter fun y => ?_).inter (isClosed_iInter fun z => ?_))
    · refine isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
      exact isClosed_eq (hv (x + y)) (ha.comp ((hv x).prodMk (hv y)))
    · refine isClosed_iInter fun _ => ?_
      have hh : IsOpen {f : F | f z = 0} := (isOpen_discrete ({0} : Set (ZMod k))).preimage (hv z)
      exact hh.isClosed_compl
  have htne (n : ℕ) : (t n).Nonempty := by
    obtain ⟨f, hnonzero⟩ := hf n.factorial n.factorial_pos
    let g (x : rootModule) : ZMod k :=
      if hx : (x : ℂ) ∈ latticeAt n.factorial then f ⟨x, hx⟩ else 0
    refine ⟨g, ?_, ?_, ?_⟩
    · have h0 : ((0 : rootModule) : ℂ) ∈ latticeAt n.factorial := (latticeAt _).zero_mem
      simp only [g, dif_pos h0]
      exact f.map_zero
    · intro x y hx hy
      have hxy : ((x + y : rootModule) : ℂ) ∈ latticeAt n.factorial := AddSubgroup.add_mem _ hx hy
      simp only [g, dif_pos hx, dif_pos hy, dif_pos hxy]
      exact f.map_add ⟨x, hx⟩ ⟨y, hy⟩
    · intro z hz
      have h : (z : ℂ) ∈ latticeAt n.factorial := AddSubgroup.subset_closure hz
      simp only [g, dif_pos h]
      exact hnonzero z hz
  have htmono (n : ℕ) : t (n + 1) ⊆ t n := by
    rintro f ⟨h₀, hadd, hroot⟩
    have hd := Nat.factorial_dvd_factorial (Nat.le_succ n)
    refine ⟨h₀, fun x y hx hy => hadd x y (latticeAt_mono hd hx) (latticeAt_mono hd hy), ?_⟩
    intro z hz
    apply hroot z
    have hz' : (z : ℂ) ^ n.factorial = 1 := hz
    obtain ⟨r, hr⟩ := hd
    show (z : ℂ) ^ (n + 1).factorial = 1
    rw [hr, pow_mul, hz', one_pow]
  obtain ⟨f, hff⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t htmono htne (htclosed 0).isCompact htclosed
  have hfn (n : ℕ) : f ∈ t n := mem_iInter.mp hff n
  let g : rootModule →+ ZMod k :=
    { toFun := f
      map_zero' := (hfn 0).1
      map_add' := fun x y => by
        obtain ⟨n, hn⟩ := eventually_mem_lattice x
        obtain ⟨m, hm⟩ := eventually_mem_lattice y
        let j := max n m
        exact (hfn j).2.1 x y
          (latticeAt_mono (Nat.factorial_dvd_factorial (le_max_left n m)) hn)
          (latticeAt_mono (Nat.factorial_dvd_factorial (le_max_right n m)) hm) }
  refine ⟨g, ?_⟩
  rintro z hz
  have hzCopy := hz
  obtain ⟨n, hn, hzn⟩ := hzCopy
  have hf' : z ∈ rootsAt n.factorial := by
    obtain ⟨r, hr⟩ := Nat.dvd_factorial hn (le_refl n)
    show z ^ n.factorial = 1
    rw [hr, pow_mul, hzn, one_pow]
  exact (hfn n).2.2 ⟨z, AddSubgroup.subset_closure hz⟩ hf'

open scoped BigOperators

private noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private theorem omega_relation : ω ^ 2 + ω + 1 = 0 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply Complex.ext <;> simp [ω, pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith only [hs]

private theorem omega_period : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * omega_relation

private def palette (z : ℂ) : Prop := ∃ a b : ℕ, z = (-1 : ℂ) ^ a * ω ^ b

private theorem palette_mul {z w : ℂ} (hz : palette z) (hw : palette w) : palette (z * w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  exact ⟨a + c, b + d, by rw [pow_add, pow_add]; ring⟩

private theorem palette_one : palette 1 := ⟨0, 0, by simp⟩
private theorem palette_neg_one : palette (-1) := ⟨1, 0, by simp⟩
private theorem palette_omega : palette ω := ⟨0, 1, by simp⟩
private theorem palette_omega_sq : palette (ω ^ 2) := ⟨0, 2, by simp⟩

private noncomputable def projection : ℂ →+ ℝ where
  toFun z := z.re + Real.sqrt 3 * z.im
  map_zero' := by simp
  map_add' z w := by simp [Complex.add_re, Complex.add_im]; ring

private theorem proj_one : projection 1 = 1 := by simp [projection]
private theorem proj_omega : projection ω = 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  change -1 / 2 + Real.sqrt 3 * (Real.sqrt 3 / 2) = 1
  nlinarith only [hs]
private theorem proj_omega_sq : projection (ω ^ 2) = -2 := by
  have h := congrArg projection omega_relation
  rw [map_add, map_add, map_zero, proj_omega, proj_one] at h
  linarith

private theorem palette_project {z : ℂ} (hz : palette z) :
    ∃ t : ℤ, projection z = (t : ℝ) ∧ 0 < |t| ∧ |t| ≤ 2 := by
  obtain ⟨a, b, rfl⟩ := hz
  rw [pow_eq_pow_mod a (by norm_num : (-1 : ℂ) ^ 2 = 1), pow_eq_pow_mod b omega_period]
  have ha : a % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb : b % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases a % 2 <;> interval_cases b % 3
  · exact ⟨1, by simp [proj_one], by decide, by decide⟩
  · exact ⟨1, by simp [proj_omega], by decide, by decide⟩
  · exact ⟨-2, by norm_num [proj_omega_sq], by decide, by decide⟩
  · exact ⟨-1, by simp [proj_one], by decide, by decide⟩
  · exact ⟨-1, by simp [proj_omega], by decide, by decide⟩
  · exact ⟨2, by norm_num [proj_omega_sq], by decide, by decide⟩

private noncomputable def phase (p j : ℕ) : ℂ :=
  if p = 2 then if j = 0 then 1 else -1
  else if j = 0 then 1 else if j = 1 then ω else if j = 2 then ω ^ 2
  else if Odd j then 1 else -1

private theorem phase_palette (p j : ℕ) : palette (phase p j) := by
  unfold phase
  split_ifs <;> first
  | exact palette_one
  | exact palette_neg_one
  | exact palette_omega
  | exact palette_omega_sq

private theorem phase_sum (p : ℕ) (hp : p.Prime) : ∑ j ∈ Finset.range p, phase p j = 0 := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · simp [phase, Finset.sum_range_succ]
  have hp3 : 3 ≤ p := by obtain ⟨r, h⟩ := hodd; have := hp.two_le; omega
  have hp2 : p ≠ 2 := by omega
  have hform : ∃ r : ℕ, p = 2 * r + 3 := by obtain ⟨r, h⟩ := hodd; exact ⟨r - 1, by omega⟩
  obtain ⟨r, hr⟩ := hform
  suffices h : ∀ r : ℕ, ∑ j ∈ Finset.range (2 * r + 3), phase p j = 0 by simpa [hr] using h r
  intro r
  induction r with
  | zero =>
    simp [phase, hp2, Finset.sum_range_succ]
    linear_combination omega_relation
  | succ r ih =>
    rw [show 2 * (r + 1) + 3 = (2 * r + 3) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have ho : Odd (2 * r + 3) := ⟨r + 1, by omega⟩
    have he : ¬ Odd (2 * r + 3 + 1) := by rintro ⟨a, ha⟩; omega
    simp [phase, hp2, ho, he, show 2 * r + 3 ≠ 1 by omega,
      show 2 * r + 3 ≠ 2 by omega,
      show 2 * r + 3 + 1 ≠ 1 by omega, show 2 * r + 3 + 1 ≠ 2 by omega]

private def shortCoeff (p b : ℕ) (j : Fin (p - 1)) : ℚ :=
  if b = p - 1 then -1 else if (j : ℕ) = b then 1 else 0

/-- The final element of a zero-sum list is minus the sum of the preceding elements. -/
private theorem short_expand {p b : ℕ} (hp : 0 < p) (hb : b < p)
    (v : ℕ → ℂ) (hv : ∑ j ∈ Finset.range p, v j = 0) :
    ∑ j : Fin (p - 1), (shortCoeff p b j : ℂ) * v j = v b := by
  classical
  by_cases hlast : b = p - 1
  · subst b
    have hh (j : Fin (p - 1)) : shortCoeff p (p - 1) j = -1 := by simp [shortCoeff]
    simp only [hh, Rat.cast_neg, Rat.cast_one, neg_one_mul,
      Finset.sum_neg_distrib, Fin.sum_univ_eq_sum_range]
    have hsplit : ∑ j ∈ Finset.range p, v j = (∑ j ∈ Finset.range (p - 1), v j) + v (p - 1) := by
      rw [← Finset.sum_range_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    rw [hsplit] at hv
    linear_combination -hv
  · have hlt : b < p - 1 := by omega
    let j : Fin (p - 1) := ⟨b, hlt⟩
    rw [Finset.sum_eq_single j]
    · simp [shortCoeff, hlast, j]
    · intro k _ hk
      have hk' : (k : ℕ) ≠ b := fun h => hk (Fin.ext h)
      simp [shortCoeff, hlast, hk']
    · simp

private def primeCoeff (p d t : ℕ) (i : Fin (p - 1) × Fin d) : ℚ :=
  if (i.2 : ℕ) = t % d then shortCoeff p (t / d % p) i.1 else 0

private theorem prime_reduce {p d : ℕ} (hd : 0 < d) (t : ℕ) (v : ℕ → ℕ → ℂ) :
    (∑ i : Fin (p - 1) × Fin d, (primeCoeff p d t i : ℂ) * v i.1 i.2) =
      ∑ j : Fin (p - 1), (shortCoeff p (t / d % p) j : ℂ) * v j (t % d) := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  let a : Fin d := ⟨t % d, Nat.mod_lt _ hd⟩
  rw [Finset.sum_eq_single a]
  · simp [primeCoeff, a]
  · intro b _ h
    have hb : (b : ℕ) ≠ t % d := fun hh => h (Fin.ext hh)
    simp [primeCoeff, hb]
  · simp

private theorem prime_power_expand {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    {z : ℂ} (hz : IsPrimitiveRoot z (d * p)) (t : ℕ) :
    (∑ i : Fin (p - 1) × Fin d, (primeCoeff p d t i : ℂ) * (z ^ (i.2 : ℕ) * (z ^ d) ^ (i.1 : ℕ))) = z ^ t := by
  let η := z ^ d
  have hη : IsPrimitiveRoot η p := IsPrimitiveRoot.pow (mul_pos hd hp.pos) hz rfl
  change (∑ i : Fin (p - 1) × Fin d, (primeCoeff p d t i : ℂ) * (z ^ (i.2 : ℕ) * η ^ (i.1 : ℕ))) = z ^ t
  rw [prime_reduce hd t (fun j r => z ^ r * η ^ j)]
  have hs := short_expand hp.pos (Nat.mod_lt (t / d) hp.pos) (η ^ ·) (hη.geom_sum_eq_zero hp.one_lt)
  calc
    (∑ j : Fin (p - 1), (shortCoeff p (t / d % p) j : ℂ) * (z ^ (t % d) * η ^ (j : ℕ))) =
      z ^ (t % d) * ∑ j : Fin (p - 1), (shortCoeff p (t / d % p) j : ℂ) * η ^ (j : ℕ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = z ^ (t % d) * η ^ (t / d % p) := by rw [hs]
    _ = z ^ t := by
      rw [← pow_eq_pow_mod (t / d) hη.pow_eq_one]
      dsimp [η]
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]

private theorem prime_phase_expand {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (t : ℕ) :
    (∑ i : Fin (p - 1) × Fin d, (primeCoeff p d t i : ℂ) * phase p i.1) = phase p (t / d % p) := by
  rw [prime_reduce hd t (fun j _ => phase p j)]
  exact short_expand hp.pos (Nat.mod_lt (t / d) hp.pos) _ (phase_sum p hp)

private theorem primitive_product {ι : Type} [Fintype ι] (q : ι → ℕ) (z : ι → ℂ)
    (hprim : ∀ i, IsPrimitiveRoot (z i) (q i)) (hcop : Pairwise fun i j => (q i).Coprime (q j)) :
    IsPrimitiveRoot (∏ i, z i) (∏ i, q i) := by
  classical
  have hp (s : Finset ι) : orderOf (∏ i ∈ s, z i) = ∏ i ∈ s, q i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hq : (q a).Coprime (∏ i ∈ s, q i) := Nat.coprime_prod_right_iff.mpr fun i hi =>
        hcop (fun h => ha (h ▸ hi))
      have hza : orderOf (z a) = q a := (hprim a).eq_orderOf.symm
      rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime (Commute.all _ _), hza, ih]
      rwa [hza, ih]
  rw [← hp Finset.univ]
  exact IsPrimitiveRoot.orderOf _

private theorem palette_product {ι : Type} [Fintype ι] (v : ι → ℂ) (hv : ∀ i, palette (v i)) :
    palette (∏ i, v i) := by
  classical
  have h (s : Finset ι) : palette (∏ i ∈ s, v i) := by
    induction s using Finset.induction_on with
    | empty => simpa using palette_one
    | insert i s hi ih => rw [Finset.prod_insert hi]; exact palette_mul (hv i) ih
  exact h Finset.univ

private theorem finite_palette (n : ℕ) (hn : 0 < n) :
    ∃ A : Subalgebra ℚ ℂ, ∃ f : A →ₗ[ℚ] ℂ, ∀ z : ℂ, z ∈ rootsAt n →
      ∃ hz : z ∈ A, palette (f ⟨z, hz⟩) := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let P := ↥n.primeFactors
  let d (i : P) := (i : ℕ) ^ (n.factorization i - 1)
  let q (i : P) := d i * (i : ℕ)
  have hp (i : P) : Nat.Prime i := Nat.prime_of_mem_primeFactors i.property
  have hd (i : P) : 0 < d i := pow_pos (hp i).pos _
  have hq (i : P) : q i = (i : ℕ) ^ (n.factorization i) := by
    have hpos := (hp i).factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors i.property)
    dsimp [q, d]
    rw [← pow_succ, Nat.sub_add_cancel hpos]
  have hqn (i : P) : 0 < q i := mul_pos (hd i) (hp i).pos
  have hprod : (∏ i : P, q i) = n := by
    simp_rw [hq]
    exact (Finset.prod_coe_sort n.primeFactors _).trans (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hcop : Pairwise fun i j : P => (q i).Coprime (q j) := by
    intro i j h
    simp only [hq]
    exact Nat.coprime_pow_primes _ _ (hp i) (hp j) (fun e => h (Subtype.ext e))
  let z (i : P) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (q i : ℂ))
  have hz (i : P) : IsPrimitiveRoot (z i) (q i) := Complex.isPrimitiveRoot_exp _ (hqn i).ne'
  let ξ : ℂ := ∏ i : P, z i
  have hξ : IsPrimitiveRoot ξ n := by simpa [ξ, hprod] using primitive_product q z hz hcop
  let A := Algebra.adjoin ℚ ({ξ} : Set ℂ)
  have hgen : ξ ∈ A := Algebra.subset_adjoin (Set.mem_singleton ξ)
  let ξ' : A := ⟨ξ, hgen⟩
  let : IsCyclotomicExtension {n} ℚ A := hξ.adjoin_isCyclotomicExtension ℚ
  have hξ' : IsPrimitiveRoot ξ' n := (IsPrimitiveRoot.coe_submonoidClass_iff).mp hξ
  have hrootA (x : ℂ) (hx : x ∈ rootsAt n) : x ∈ A := by
    obtain ⟨a, -, ha⟩ := hξ.eq_pow_of_pow_eq_one hx
    rw [← ha]
    exact A.pow_mem hgen _
  have hvA (i : P) : z i ∈ A := by
    apply hrootA
    obtain ⟨e, he⟩ := (hprod ▸ Finset.dvd_prod_of_mem q (Finset.mem_univ i) : q i ∣ n)
    change z i ^ n = 1
    rw [he, pow_mul, (hz i).pow_eq_one, one_pow]
  let v (i : P) : A := ⟨z i, hvA i⟩
  let I := ∀ i : P, Fin ((i : ℕ) - 1) × Fin (d i)
  let b (m : I) : A := ∏ i : P, (v i) ^ ((m i).2 : ℕ) * ((v i) ^ (d i)) ^ ((m i).1 : ℕ)
  let weight (m : I) : ℂ := ∏ i : P, phase i (m i).1
  let c (t : ℕ) (m : I) : ℚ := ∏ i : P, primeCoeff i (d i) t (m i)
  have hcard : Fintype.card I = Module.finrank ℚ A := by
    rw [IsCyclotomicExtension.finrank A (Polynomial.cyclotomic.irreducible_rat hn)]
    rw [Nat.totient_eq_prod_factorization hn.ne']
    simp only [I, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, Finsupp.prod]
    rw [Nat.support_factorization]
    calc
      (∏ i : P, ((i : ℕ) - 1) * d i) =
          ∏ i : P, (i : ℕ) ^ (n.factorization i - 1) * ((i : ℕ) - 1) := by
        apply Finset.prod_congr rfl
        intro i _
        simp only [d, mul_comm]
      _ = _ := Finset.prod_coe_sort n.primeFactors (fun i : ℕ => i ^ (n.factorization i - 1) * (i - 1))
  have hbc (m : I) : A.val (b m) =
      ∏ i : P, z i ^ ((m i).2 : ℕ) * (z i ^ d i) ^ ((m i).1 : ℕ) := by
    change A.val (∏ i : P, (v i) ^ ((m i).2 : ℕ) * ((v i) ^ (d i)) ^ ((m i).1 : ℕ)) = _
    rw [map_prod]
    simp only [map_mul, map_pow]
    rfl
  have hb (t : ℕ) : ξ' ^ t = ∑ m : I, c t m • b m := by
    apply Subtype.ext
    change ξ ^ t = A.val (∑ m : I, c t m • b m)
    rw [map_sum]
    simp only [map_smul, Rat.smul_def, c, Rat.cast_prod, hbc]
    simp only [ξ, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    have he := Fintype.prod_sum (fun (i : P) (j : Fin ((i : ℕ) - 1) × Fin (d i)) =>
      (primeCoeff i (d i) t j : ℂ) * (z i ^ (j.2 : ℕ) * (z i ^ d i) ^ (j.1 : ℕ)))
    rw [← he]
    exact Finset.prod_congr rfl (fun i _ => (prime_power_expand (hp i) (hd i) (hz i) t).symm)
  let PB := hξ'.powerBasis ℚ
  have hspan : Submodule.span ℚ (Set.range b) = ⊤ := by
    apply top_unique
    rw [← PB.basis.span_eq]
    apply Submodule.span_le.mpr
    rintro x ⟨j, rfl⟩
    rw [PB.basis_eq_pow, show PB.gen = ξ' by simp [PB], hb]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  let B : Module.Basis I ℚ A := Module.Basis.mk
    (linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge hcard) hspan.ge
  let f : A →ₗ[ℚ] ℂ := B.constr ℚ weight
  have hf (m : I) : f (b m) = weight m := by
    simpa [f, B, Module.Basis.mk_apply] using B.constr_basis ℚ weight m
  refine ⟨A, f, fun x hx => ⟨hrootA x hx, ?_⟩⟩
  obtain ⟨t, -, ht⟩ := hξ.eq_pow_of_pow_eq_one hx
  have hxt : (⟨x, hrootA x hx⟩ : A) = ξ' ^ t := Subtype.ext ht.symm
  rw [hxt, hb, map_sum]
  simp only [LinearMap.map_smul, hf, Rat.smul_def, c, weight, Rat.cast_prod, ← Finset.prod_mul_distrib]
  have he := Fintype.prod_sum (fun (i : P) (j : Fin ((i : ℕ) - 1) × Fin (d i)) =>
    (primeCoeff i (d i) t j : ℂ) * phase i j.1)
  rw [← he]
  simp_rw [prime_phase_expand (hp _) (hd _) _]
  exact palette_product _ (fun i => phase_palette _ _)

private theorem finite_nonzero (k n : ℕ) (hk : 2 < k) (hn : 0 < n) :
    ∃ f : latticeAt n →+ ZMod k,
      ∀ z : ℂ, (hz : z ∈ rootsAt n) → f ⟨z, AddSubgroup.subset_closure hz⟩ ≠ 0 := by
  obtain ⟨A, f, hf⟩ := finite_palette n hn
  let realMap : A →+ ℝ := projection.comp f.toAddMonoidHom
  let intMap : ℤ →+ ℝ := Int.castAddHom ℝ
  let integers := intMap.range
  let allowed : AddSubgroup ℂ := (integers.comap realMap).map A.val.toAddMonoidHom
  have hallowed : latticeAt n ≤ allowed := by
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    obtain ⟨ha, hphase⟩ := hf z hz
    obtain ⟨t, hproj, -, -⟩ := palette_project hphase
    exact ⟨⟨z, ha⟩, ⟨t, hproj.symm⟩, rfl⟩
  have hA (x : latticeAt n) : (x : ℂ) ∈ A := by
    obtain ⟨z, hz, e⟩ := hallowed x.property
    exact e ▸ z.property
  let lift : latticeAt n →+ A :=
    { toFun := fun x => ⟨x, hA x⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hreal (x : latticeAt n) : realMap (lift x) ∈ integers := by
    obtain ⟨z, hz, e⟩ := hallowed x.property
    have hq : z = lift x := Subtype.ext e
    exact hq ▸ hz
  let values : latticeAt n →+ integers :=
    { toFun := fun x => ⟨realMap (lift x), hreal x⟩
      map_zero' := by
        apply Subtype.ext
        change realMap (lift 0) = 0
        rw [map_zero, map_zero]
      map_add' := fun x y => by
        apply Subtype.ext
        change realMap (lift (x + y)) = realMap (lift x) + realMap (lift y)
        rw [map_add, map_add]  }
  let eqv : ℤ ≃+ integers := AddMonoidHom.ofInjective (f := intMap) (by
    intro x y h
    exact (Int.cast_inj (α := ℝ)).mp h)
  let g := (Int.castAddHom (ZMod k)).comp (eqv.symm.toAddMonoidHom.comp values)
  refine ⟨g, fun z hz => ?_⟩
  obtain ⟨ha, hphase⟩ := hf z hz
  obtain ⟨t, htr, ht₁, ht₂⟩ := palette_project hphase
  have ht : values ⟨z, AddSubgroup.subset_closure hz⟩ = eqv t := Subtype.ext htr
  change ((eqv.symm (values ⟨z, AddSubgroup.subset_closure hz⟩) : ℤ) : ZMod k) ≠ 0
  rw [ht, AddEquiv.symm_apply_apply]
  intro he
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd t k).mp he
  have hdivabs : (k : ℤ) ∣ |t| := by
    rcases le_total 0 t with hs | hs
    · simpa only [abs_of_nonneg hs] using hdiv
    · simpa only [abs_of_nonpos hs] using (dvd_neg.mpr hdiv)
  have htk : (k : ℤ) ≤ |t| := Int.le_of_dvd ht₁ hdivabs
  omega

end OMA.S_mo_245346

/-- Prime-power cyclotomic bases reduce all roots to a six-value palette.
Compactness then assembles the finite-degree additive assignments. -/
theorem OMA.solution : type_of% @OMA.S_mo_245346.main := by
  intro k hk
  exact OMA.S_mo_245346.global_of_finite k (by omega) (fun n hn =>
    OMA.S_mo_245346.finite_nonzero k n hk hn)
