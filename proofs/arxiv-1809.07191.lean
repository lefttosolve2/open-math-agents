import OMAStatements.S_arxiv_1809_07191

namespace OMA.X_arxiv_1809_07191
open OMA.S_arxiv_1809_07191

section
variable (G : AddSubgroup ℚ)

def mulMap (q : ℚ) (hq : ∀ x ∈ G, q * x ∈ G) : AddMonoid.End G where
  toFun x := ⟨q * x, hq x x.2⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

theorem closure_mul (q : ℚ) (hq : q ∈ Subring.closure (invertedPrimes G)) :
    ∀ x ∈ G, q * x ∈ G := by
  induction hq using Subring.closure_induction with
  | mem r hr =>
    obtain ⟨p, _, rfl, hp⟩ := hr
    intro x hx
    have := hp x hx 1
    rw [pow_one] at this
    rw [inv_mul_eq_div]; exact this
  | zero => intro x _; simp
  | one => intro x hx; simpa using hx
  | add a b _ _ ha hb => intro x hx; rw [add_mul]; exact G.add_mem (ha x hx) (hb x hx)
  | neg a _ ha => intro x hx; rw [neg_mul]; exact G.neg_mem (ha x hx)
  | mul a b _ _ ha hb => intro x hx; rw [mul_assoc]; exact ha _ (hb x hx)

noncomputable def phi : Subring.closure (invertedPrimes G) →+* AddMonoid.End G where
  toFun q := mulMap G q.1 (closure_mul G q.1 q.2)
  map_one' := by
    ext x; show (1 : ℚ) * (x : ℚ) = (x : ℚ); simp
  map_mul' a b := by
    ext x; show ((a : ℚ) * b) * (x : ℚ) = (a : ℚ) * ((b : ℚ) * x); ring
  map_zero' := by
    ext x; show (0 : ℚ) * (x : ℚ) = 0; simp
  map_add' a b := by
    ext x; show ((a : ℚ) + b) * (x : ℚ) = (a : ℚ) * x + (b : ℚ) * x; ring

theorem inv_den_mem (b : ℕ) :
    (∀ p : ℕ, p.Prime → p ∣ b → ((p : ℚ))⁻¹ ∈ Subring.closure (invertedPrimes G)) →
      ((b : ℚ))⁻¹ ∈ Subring.closure (invertedPrimes G) := by
  induction b using Nat.recOnMul with
  | zero => intro _; simp
  | one => intro _; simp
  | prime p hp => intro h; exact h p hp dvd_rfl
  | mul a b iha ihb =>
    intro h
    rw [Nat.cast_mul, mul_inv]
    exact Subring.mul_mem _ (iha fun p hp hd => h p hp (dvd_mul_of_dvd_left hd b))
      (ihb fun p hp hd => h p hp (dvd_mul_of_dvd_right hd a))

end

end OMA.X_arxiv_1809_07191

open OMA.S_arxiv_1809_07191 OMA.X_arxiv_1809_07191 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_07191.main := by
  intro G h1
  refine ⟨RingEquiv.ofBijective (phi G) ⟨?_, ?_⟩⟩
  · intro a b hab
    have := congrArg (fun f : AddMonoid.End G => ((f ⟨1, h1⟩ : G) : ℚ)) hab
    change (a : ℚ) * 1 = (b : ℚ) * 1 at this
    simp only [mul_one] at this
    exact Subtype.ext this
  · intro f
    set q : ℚ := ((f ⟨1, h1⟩ : G) : ℚ) with hqdef
    -- f is multiplication by q
    have hf : ∀ x : G, ((f x : G) : ℚ) = q * x := by
      intro x
      have hx : ((x : ℚ)).den • x = ((x : ℚ)).num • (⟨1, h1⟩ : G) := by
        ext; simp [Rat.mul_den_eq_num, mul_comm]
      have := congrArg (fun y : G => (y : ℚ)) (congrArg f hx)
      simp only [map_nsmul, map_zsmul, AddSubgroup.coe_nsmul, AddSubgroup.coe_zsmul,
        nsmul_eq_mul, zsmul_eq_mul] at this
      have hd : ((((x : ℚ)).den : ℕ) : ℚ) ≠ 0 := by positivity
      rw [← hqdef] at this
      apply mul_left_cancel₀ hd
      rw [this, ← Rat.mul_den_eq_num (x : ℚ)]
      ring
    have hqG : ∀ x ∈ G, q * x ∈ G := fun x hx => by rw [← hf ⟨x, hx⟩]; exact (f ⟨x, hx⟩).2
    have hpow : ∀ n : ℕ, ∀ x ∈ G, q ^ n * x ∈ G := by
      intro n
      induction n with
      | zero => intro x hx; simpa using hx
      | succ n ih => intro x hx; rw [pow_succ, mul_assoc]; exact ih _ (hqG x hx)
    have hprime : ∀ p : ℕ, p.Prime → p ∣ q.den →
        ((p : ℚ))⁻¹ ∈ Subring.closure (invertedPrimes G) := by
      intro p hp hpd
      apply Subring.subset_closure
      refine ⟨p, hp, rfl, ?_⟩
      intro x hx n
      have hndvd : ¬ p ∣ q.num.natAbs := by
        intro h
        have := Nat.dvd_gcd h hpd
        rw [q.reduced] at this
        exact hp.one_lt.ne' (Nat.dvd_one.mp this)
      have hcop : IsCoprime (q.num ^ n) ((p : ℤ) ^ n) := by
        apply IsCoprime.pow
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
        simp only [Int.natAbs_natCast]
        exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd))
      obtain ⟨u, v, huv⟩ := hcop
      obtain ⟨c, hc⟩ := hpd
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hden : (q.den : ℚ) ≠ 0 := by positivity
      have key : x / (p : ℚ) ^ n =
          (u : ℚ) * ((c : ℚ) ^ n * (q ^ n * x)) + (v : ℚ) * x := by
        have hq : q = q.num / q.den := (Rat.num_div_den q).symm
        have hc' : (q.den : ℚ) = p * c := by exact_mod_cast hc
        have huv' : (u : ℚ) * (q.num : ℚ) ^ n + (v : ℚ) * (p : ℚ) ^ n = 1 := by
          exact_mod_cast huv
        have hc0 : (c : ℚ) ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hc'; exact hden hc'
        calc x / (p : ℚ) ^ n = x / (p : ℚ) ^ n * ((u : ℚ) * (q.num : ℚ) ^ n + (v : ℚ) * (p : ℚ) ^ n) := by
              rw [huv', mul_one]
          _ = _ := by
              have hqn : q ^ n = (q.num : ℚ) ^ n / (q.den : ℚ) ^ n := by
                rw [← div_pow, Rat.num_div_den]
              rw [hqn, hc']
              field_simp
              ring
      rw [key]
      apply G.add_mem
      · rw [← zsmul_eq_mul]; apply G.zsmul_mem
        rw [← Nat.cast_pow, ← nsmul_eq_mul]; apply G.nsmul_mem
        exact hpow n x hx
      · rw [← zsmul_eq_mul]; exact G.zsmul_mem hx v
    have hqS : q ∈ Subring.closure (invertedPrimes G) := by
      rw [← Rat.num_div_den q, div_eq_mul_inv]
      exact Subring.mul_mem _ (intCast_mem _ _) (inv_den_mem G q.den hprime)
    refine ⟨⟨q, hqS⟩, ?_⟩
    ext x
    show q * (x : ℚ) = ((f x : G) : ℚ)
    rw [hf]
