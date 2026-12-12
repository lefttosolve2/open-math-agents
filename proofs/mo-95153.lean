import OMAStatements.S_mo_95153

namespace OMA.S_mo_95153

private lemma prime_not_dvd_factorial {p m : ℕ} (hp : Nat.Prime p) (hmp : m < p) :
    ¬ p ∣ m.factorial := by
  induction m with
  | zero =>
    simpa using hp.not_dvd_one
  | succ m ih =>
    rw [Nat.factorial_succ]
    intro h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hmp h1
    · exact ih (by omega) h2

private lemma prime_dvd_choose {p j : ℕ} (hp : Nat.Prime p) (hj1 : 1 ≤ j) (hjp : j < p) :
    p ∣ Nat.choose p j := by
  have hfac : Nat.choose p j * j.factorial * (p - j).factorial = p.factorial :=
    Nat.choose_mul_factorial_mul_factorial (le_of_lt hjp)
  have hdvd : p ∣ Nat.choose p j * j.factorial * (p - j).factorial := by
    rw [hfac]
    exact Nat.dvd_factorial hp.pos (le_refl p)
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · rcases hp.dvd_mul.mp h1 with h3 | h4
    · exact h3
    · exact absurd h4 (prime_not_dvd_factorial hp hjp)
  · exact absurd h2 (prime_not_dvd_factorial hp (by omega))

private lemma pow_prime_sub_pow_prime_of_pd {p : ℕ} (hp : Nat.Prime p)
    {B A : Type*} [CommRing B] [CommRing A] (π : B →+* A)
    (hpd : ∀ y : B, π y = 0 → ∃ z : B, π z = 0 ∧ y ^ p = (p : B) * z)
    (u v : B) (r : ℕ) (huv : ∃ y : B, π y = 0 ∧ u = v + (p : B) ^ r * y) :
    ∃ z : B, π z = 0 ∧ u ^ p = v ^ p + (p : B) ^ (r + 1) * z := by
  rcases huv with ⟨y, hy, rfl⟩
  rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, mul_one, add_comm]
  have hp_pos : 0 < p := hp.pos
  have hsplit : (∑ m ∈ Finset.range p, v ^ m * ((p : B) ^ r * y) ^ (p - m) * (p.choose m : B)) =
      ((p : B) ^ r * y) ^ p +
      ∑ m ∈ (Finset.range p).erase 0, v ^ m * ((p : B) ^ r * y) ^ (p - m) * (p.choose m : B) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp_pos)]
    simp
  rw [hsplit]
  rcases hpd y hy with ⟨y', hy', hyp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hlead_exp : r + 1 ≤ r * p + 1 := by
    have : r * 1 ≤ r * p := Nat.mul_le_mul_left r hp.one_le
    omega
  have hlead : ((p : B) ^ r * y) ^ p =
      (p : B) ^ (r + 1) * ((p : B) ^ (r * p + 1 - (r + 1)) * y') := by
    rw [mul_pow, ← pow_mul, hyp, ← mul_assoc, ← pow_succ, ← mul_assoc, ← pow_add,
      Nat.add_sub_of_le hlead_exp]
  have hterm : ∀ m ∈ (Finset.range p).erase 0,
      ∃ z : B, π z = 0 ∧
        v ^ m * ((p : B) ^ r * y) ^ (p - m) * (p.choose m : B) = (p : B) ^ (r + 1) * z := by
    intro m hm
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hmp : m < p := Finset.mem_range.mp (Finset.mem_erase.mp hm).2
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    rcases prime_dvd_choose hp hm1 hmp with ⟨k, hk⟩
    have hpm : 1 ≤ p - m := by omega
    have hexp : r ≤ r * (p - m) := by
      simpa using Nat.mul_le_mul_left r hpm
    refine ⟨v ^ m * (p : B) ^ (r * (p - m) - r) * y ^ (p - m) * (k : B), ?_, ?_⟩
    · simp [hy, zero_pow (by omega : p - m ≠ 0)]
    · rw [hk, Nat.cast_mul, mul_pow, ← pow_mul]
      calc
        v ^ m * ((p : B) ^ (r * (p - m)) * y ^ (p - m)) * ((p : B) * (k : B))
            = (p : B) ^ (r * (p - m)) * (p : B) * (v ^ m * y ^ (p - m) * (k : B)) := by ring
        _ = (p : B) ^ (r + 1) * (p : B) ^ (r * (p - m) - r) * (v ^ m * y ^ (p - m) * (k : B)) := by
            rw [← pow_succ, ← pow_add]
            congr 2
            omega
        _ = (p : B) ^ (r + 1) * (v ^ m * (p : B) ^ (r * (p - m) - r) * y ^ (p - m) * (k : B)) := by
            ring
  choose f hf_ker hf_eq using hterm
  refine ⟨(p : B) ^ (r * p + 1 - (r + 1)) * y' +
      ∑ m ∈ ((Finset.range p).erase 0).attach, f m.1 m.2, ?_, ?_⟩
  · rw [map_add, map_mul, hy', mul_zero, zero_add, map_sum]
    exact Finset.sum_eq_zero (fun m _ => hf_ker m.1 m.2)
  · rw [mul_add, ← hlead, Finset.mul_sum]
    congr 1
    congr 1
    rw [← Finset.sum_attach ((Finset.range p).erase 0)
      (fun m => v ^ m * ((p : B) ^ r * y) ^ (p - m) * (p.choose m : B))]
    refine Finset.sum_congr rfl (fun m _ => hf_eq m.1 m.2)

private lemma pow_prime_pow_congr {p : ℕ} (hp : Nat.Prime p)
    {B A : Type*} [CommRing B] [CommRing A] (π : B →+* A)
    (hpd : ∀ y : B, π y = 0 → ∃ z : B, π z = 0 ∧ y ^ p = (p : B) * z)
    (u v : B) (huv : π u = π v) :
    ∀ k : ℕ, ∃ z : B, π z = 0 ∧ u ^ (p ^ k) = v ^ (p ^ k) + (p : B) ^ k * z := by
  intro k
  induction k with
  | zero =>
    refine ⟨u - v, ?_, ?_⟩
    · rw [map_sub, huv, sub_self]
    · simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul]
    exact pow_prime_sub_pow_prime_of_pd hp π hpd (u ^ (p ^ k)) (v ^ (p ^ k)) k ih

private lemma ghostComponent_eq_sum (p n : ℕ) [Fact (Nat.Prime p)] {B : Type*} [CommRing B]
    (x : WittVector p B) :
    WittVector.ghostComponent n x =
      ∑ i ∈ Finset.range (n + 1), (p : B) ^ i * (x.coeff i) ^ (p ^ (n - i)) := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [MvPolynomial.aeval_X]

private lemma ghostComponent_eq_range_sum {p n : ℕ} [Fact (Nat.Prime p)] {B : Type*} [CommRing B]
    (hpn : (p : B) ^ n = 0) (x : WittVector p B) :
    WittVector.ghostComponent n x =
      ∑ i ∈ Finset.range n, (p : B) ^ i * (x.coeff i) ^ (p ^ (n - i)) := by
  rw [ghostComponent_eq_sum, Finset.sum_range_succ, hpn, zero_mul, add_zero]

private lemma ghostComponent_eq_of_coeff_eq {p n : ℕ} [Fact (Nat.Prime p)]
    {B A : Type*} [CommRing B] [CommRing A] (π : B →+* A)
    (hπ : IsPDThickeningMod p n π) (x y : WittVector p B)
    (hxy : ∀ i < n, π (x.coeff i) = π (y.coeff i)) :
    WittVector.ghostComponent n x = WittVector.ghostComponent n y := by
  rw [ghostComponent_eq_range_sum hπ.2.1, ghostComponent_eq_range_sum hπ.2.1]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hin : i < n := Finset.mem_range.mp hi
  rcases pow_prime_pow_congr (Fact.out : Nat.Prime p) π hπ.2.2 (x.coeff i) (y.coeff i)
      (hxy i hin) (n - i) with ⟨z, _, hz⟩
  rw [hz, mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hin), hπ.2.1,
    zero_mul, add_zero]

private lemma map_ghostComponent_comm {p n : ℕ} [Fact (Nat.Prime p)]
    {B₁ B₂ : Type*} [CommRing B₁] [CommRing B₂] (f : B₁ →+* B₂) (x : WittVector p B₁) :
    f (WittVector.ghostComponent n x) = WittVector.ghostComponent n (WittVector.map f x) := by
  rw [ghostComponent_eq_sum, ghostComponent_eq_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul, map_pow, map_pow, map_natCast, WittVector.map_coeff]

private lemma exists_unique_fontaineMessing {p n : ℕ} [Fact (Nat.Prime p)] (hn : 1 ≤ n)
    {B A : Type*} [CommRing B] [CommRing A] (π : B →+* A) (hπ : IsPDThickeningMod p n π) :
    ∃! θ : WittVector p A →+* B,
      IsFontaineMessingMap p n π θ ∧
      (∀ (a : WittVector p A) (b : ℕ → B),
        (∀ i < n, π (b i) = a.coeff i) →
        θ a = ∑ i ∈ Finset.range n, (p : B) ^ i * (b i) ^ (p ^ (n - i))) ∧
      (∀ a₁ a₂ : WittVector p A,
        (∀ i < n, a₁.coeff i = a₂.coeff i) → θ a₁ = θ a₂) ∧
      ((p : A) = 0 → ∀ a : WittVector p A, π (θ a) = (a.coeff 0) ^ (p ^ n)) := by
  let lift : WittVector p A → WittVector p B :=
    fun a => WittVector.mk' (fun i => Classical.choose (hπ.1 (a.coeff i)))
  have hlift : ∀ a : WittVector p A, WittVector.map π (lift a) = a := by
    intro a
    ext i
    rw [WittVector.map_coeff]
    exact Classical.choose_spec (hπ.1 (a.coeff i))
  have hwell : ∀ x y : WittVector p B, WittVector.map π x = WittVector.map π y →
      WittVector.ghostComponent n x = WittVector.ghostComponent n y := by
    intro x y hxy
    refine ghostComponent_eq_of_coeff_eq π hπ x y (fun i _ => ?_)
    have hi := congrArg (fun w => w.coeff i) hxy
    simpa [WittVector.map_coeff] using hi
  let θ : WittVector p A →+* B :=
    { toFun := fun a => WittVector.ghostComponent n (lift a)
      map_one' := by
        have h1 : WittVector.map π (lift 1) = WittVector.map π 1 := by
          rw [hlift, map_one]
        rw [hwell _ _ h1, map_one]
      map_mul' := fun a₁ a₂ => by
        have hm : WittVector.map π (lift (a₁ * a₂)) = WittVector.map π (lift a₁ * lift a₂) := by
          rw [hlift, map_mul, hlift, hlift]
        rw [hwell _ _ hm, map_mul]
      map_zero' := by
        have h0 : WittVector.map π (lift 0) = WittVector.map π 0 := by
          rw [hlift, map_zero]
        rw [hwell _ _ h0, map_zero]
      map_add' := fun a₁ a₂ => by
        have ha : WittVector.map π (lift (a₁ + a₂)) = WittVector.map π (lift a₁ + lift a₂) := by
          rw [hlift, map_add, hlift, hlift]
        rw [hwell _ _ ha, map_add] }
  have hfm : IsFontaineMessingMap p n π θ := by
    ext x
    change WittVector.ghostComponent n (lift (WittVector.map π x)) = WittVector.ghostComponent n x
    exact hwell _ _ (hlift (WittVector.map π x))
  have hformula : ∀ (a : WittVector p A) (b : ℕ → B),
      (∀ i < n, π (b i) = a.coeff i) →
      θ a = ∑ i ∈ Finset.range n, (p : B) ^ i * (b i) ^ (p ^ (n - i)) := by
    intro a b hb
    change WittVector.ghostComponent n (lift a) = _
    let xb : WittVector p B := WittVector.mk' b
    have heq : WittVector.ghostComponent n (lift a) =
        WittVector.ghostComponent n xb := by
      refine ghostComponent_eq_of_coeff_eq π hπ (lift a) xb (fun i hi => ?_)
      have h1 : π ((lift a).coeff i) = a.coeff i := by
        have := congrArg (fun w => w.coeff i) (hlift a)
        simpa [WittVector.map_coeff] using this
      rw [h1, ← hb i hi]
    rw [heq, ghostComponent_eq_range_sum hπ.2.1]
  have htrunc : ∀ a₁ a₂ : WittVector p A,
      (∀ i < n, a₁.coeff i = a₂.coeff i) → θ a₁ = θ a₂ := by
    intro a₁ a₂ h12
    change WittVector.ghostComponent n (lift a₁) = WittVector.ghostComponent n (lift a₂)
    refine ghostComponent_eq_of_coeff_eq π hπ (lift a₁) (lift a₂) (fun i hi => ?_)
    have h1 := congrArg (fun w => w.coeff i) (hlift a₁)
    have h2 := congrArg (fun w => w.coeff i) (hlift a₂)
    simp only [WittVector.map_coeff] at h1 h2
    rw [h1, h2, h12 i hi]
  have hfrob : (p : A) = 0 → ∀ a : WittVector p A, π (θ a) = (a.coeff 0) ^ (p ^ n) := by
    intro hpA a
    have h1 := hformula a (fun i => (lift a).coeff i) (fun i _ => by
      have := congrArg (fun w => w.coeff i) (hlift a)
      simpa [WittVector.map_coeff] using this)
    rw [h1, map_sum]
    have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0mem]
    have hrest : (∑ i ∈ (Finset.range n).erase 0,
        π ((p : B) ^ i * ((lift a).coeff i) ^ (p ^ (n - i)))) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      rw [map_mul, map_pow, map_natCast, hpA, zero_pow hi0, zero_mul]
    rw [hrest, add_zero, pow_zero, one_mul, map_pow, Nat.sub_zero]
    have h0 := congrArg (fun w => w.coeff 0) (hlift a)
    simp only [WittVector.map_coeff] at h0
    rw [h0]
  refine ⟨θ, ⟨hfm, hformula, htrunc, hfrob⟩, ?_⟩
  intro θ' hθ'
  ext a
  have h1 := congrArg (fun φ : WittVector p B →+* B => φ (lift a)) hθ'.1
  have h2 := congrArg (fun φ : WittVector p B →+* B => φ (lift a)) hfm
  simp only [RingHom.comp_apply, hlift] at h1 h2
  rw [h1, ← h2]

private lemma fontaineMessing_compat {p n : ℕ} [Fact (Nat.Prime p)]
    {B₁ B₂ A : Type*} [CommRing B₁] [CommRing B₂] [CommRing A]
    (π₁ : B₁ →+* A) (π₂ : B₂ →+* A) (f : B₁ →+* B₂)
    (θ₁ : WittVector p A →+* B₁) (θ₂ : WittVector p A →+* B₂)
    (hπ₁ : IsPDThickeningMod p n π₁)
    (hf : π₂.comp f = π₁)
    (hθ₁ : IsFontaineMessingMap p n π₁ θ₁)
    (hθ₂ : IsFontaineMessingMap p n π₂ θ₂) :
    f.comp θ₁ = θ₂ := by
  ext a
  let x : WittVector p B₁ := WittVector.mk' (fun i => Classical.choose (hπ₁.1 (a.coeff i)))
  have hx : WittVector.map π₁ x = a := by
    ext i
    rw [WittVector.map_coeff]
    exact Classical.choose_spec (hπ₁.1 (a.coeff i))
  have h1 := congrArg (fun φ : WittVector p B₁ →+* B₁ => φ x) hθ₁
  have h2 := congrArg (fun φ : WittVector p B₂ →+* B₂ => φ (WittVector.map f x)) hθ₂
  simp only [RingHom.comp_apply] at h1 h2
  have hmap : WittVector.map π₂ (WittVector.map f x) = a := by
    ext i
    rw [WittVector.map_coeff, WittVector.map_coeff]
    have hfi := congrArg (fun φ : B₁ →+* A => φ (x.coeff i)) hf
    simp only [RingHom.comp_apply] at hfi
    rw [hfi]
    have hxi := congrArg (fun w => w.coeff i) hx
    simpa [WittVector.map_coeff] using hxi
  rw [hx] at h1
  rw [hmap] at h2
  change f (θ₁ a) = θ₂ a
  rw [h1, map_ghostComponent_comm, ← h2]

private lemma quotient_mod_p_pow_isPDThickening {p n : ℕ} [Fact (Nat.Prime p)] (hn : 1 ≤ n)
    (R : Type*) [CommRing R] :
    ∃ π : R ⧸ Ideal.span {(p : R) ^ n} →+* R ⧸ Ideal.span {(p : R)},
      (∀ r : R, π (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ r) ∧
      IsPDThickeningMod p n π := by
  have hle : Ideal.span {(p : R) ^ n} ≤ Ideal.span {(p : R)} := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    refine ⟨(p : R) ^ (n - 1), ?_⟩
    rw [← pow_succ', Nat.sub_add_cancel hn]
  let π : R ⧸ Ideal.span {(p : R) ^ n} →+* R ⧸ Ideal.span {(p : R)} := Ideal.Quotient.factor hle
  refine ⟨π, fun r => rfl, ?_, ?_, ?_⟩
  · intro q
    refine Quotient.inductionOn q (fun r => ⟨Ideal.Quotient.mk _ r, rfl⟩)
  · have hcast : (p : R ⧸ Ideal.span {(p : R) ^ n}) ^ n =
        Ideal.Quotient.mk (Ideal.span {(p : R) ^ n}) ((p : R) ^ n) := by
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : R) ^ n})), ← map_pow]
    rw [hcast, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  · intro y hy
    refine Quotient.inductionOn y (fun r hr => ?_) hy
    have hmem : r ∈ Ideal.span {(p : R)} := Ideal.Quotient.eq_zero_iff_mem.mp hr
    rcases Ideal.mem_span_singleton.mp hmem with ⟨u, rfl⟩
    have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    refine ⟨Ideal.Quotient.mk _ ((p : R) ^ (p - 1) * u ^ p), ?_, ?_⟩
    · change Ideal.Quotient.mk (Ideal.span {(p : R)}) ((p : R) ^ (p - 1) * u ^ p) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨(p : R) ^ (p - 2) * u ^ p, ?_⟩
      rw [← mul_assoc, ← pow_succ']
      congr 2
      omega
    · change (Ideal.Quotient.mk (Ideal.span {(p : R) ^ n}) ((p : R) * u)) ^ p = _
      have hmk_p : (p : R ⧸ Ideal.span {(p : R) ^ n}) =
          Ideal.Quotient.mk (Ideal.span {(p : R) ^ n}) (p : R) := by
        rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : R) ^ n}))]
      rw [hmk_p, ← map_pow, ← map_mul]
      congr 1
      rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]

theorem solution :
    ∀ (p n : ℕ) [Fact (Nat.Prime p)], 1 ≤ n →
      (∀ {B A : Type*} [CommRing B] [CommRing A] (π : B →+* A),
        IsPDThickeningMod p n π →
        ∃! θ : WittVector p A →+* B,
          IsFontaineMessingMap p n π θ ∧
          (∀ (a : WittVector p A) (b : ℕ → B),
            (∀ i < n, π (b i) = a.coeff i) →
            θ a = ∑ i ∈ Finset.range n, (p : B) ^ i * (b i) ^ (p ^ (n - i))) ∧
          (∀ a₁ a₂ : WittVector p A,
            (∀ i < n, a₁.coeff i = a₂.coeff i) → θ a₁ = θ a₂) ∧
          ((p : A) = 0 → ∀ a : WittVector p A, π (θ a) = (a.coeff 0) ^ (p ^ n))) ∧
      (∀ {B₁ B₂ A : Type*} [CommRing B₁] [CommRing B₂] [CommRing A]
        (π₁ : B₁ →+* A) (π₂ : B₂ →+* A) (f : B₁ →+* B₂)
        (θ₁ : WittVector p A →+* B₁) (θ₂ : WittVector p A →+* B₂),
        IsPDThickeningMod p n π₁ →
        IsPDThickeningMod p n π₂ →
        π₂.comp f = π₁ →
        IsFontaineMessingMap p n π₁ θ₁ →
        IsFontaineMessingMap p n π₂ θ₂ →
        f.comp θ₁ = θ₂) ∧
      (∀ (R : Type*) [CommRing R],
        ∃ π : R ⧸ Ideal.span {(p : R) ^ n} →+* R ⧸ Ideal.span {(p : R)},
          (∀ r : R, π (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ r) ∧
          IsPDThickeningMod p n π) := by
  intro p n _ hn
  refine ⟨fun π hπ => exists_unique_fontaineMessing hn π hπ,
    fun π₁ π₂ f θ₁ θ₂ hπ₁ _ hf hθ₁ hθ₂ => fontaineMessing_compat π₁ π₂ f θ₁ θ₂ hπ₁ hf hθ₁ hθ₂,
    fun R _ => quotient_mod_p_pow_isPDThickening hn R⟩

end OMA.S_mo_95153

theorem OMA.solution : type_of% @OMA.S_mo_95153.main :=
  OMA.S_mo_95153.solution
