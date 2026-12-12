import OMAReductions.R_Jacobson_jacobson_conjecture_R1_H2_R1

-- Reduction Jacobson.jacobson_conjecture.R1.H2.R1.H2.R1 of step Jacobson.jacobson_conjecture.R1.H2.R1.H2
-- Credit: @para1lel

namespace OMA.R_Jacobson_jacobson_conjecture_R1_H2_R1_H2_R1

private theorem exists_rat_algebra {S : Type*} [Ring S]
    (hu : ∀ a : ℕ, 0 < a → IsUnit (a : S)) : ∃ _ : Algebra ℚ S, True := by
  let g : ℤ →+* Subring.center S := Int.castRingHom (Subring.center S)
  have hunit (z : nonZeroDivisors ℤ) : IsUnit (g z) := by
    have hzS : IsUnit ((z : ℤ) : S) := by
      obtain ⟨z, hz⟩ := z
      have hne : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hz
      rcases z with n | n
      · change IsUnit (((n : ℕ) : ℤ) : S)
        rw [Int.cast_natCast]
        exact hu n (Nat.pos_of_ne_zero (fun hn => hne (by simp [hn])))
      · simpa only [Int.cast_negSucc, ← Nat.cast_succ] using (hu (n + 1) (by omega)).neg
    obtain ⟨u, hu⟩ := hzS
    have ucentral (x : S) : Commute x (u : S) := by
      rw [hu]
      exact (Int.cast_commute (z : ℤ) x).symm
    let v : Subring.center S := ⟨↑u⁻¹, Subring.mem_center_iff.mpr
      (fun x => (ucentral x).units_inv_right.eq)⟩
    apply isUnit_iff_exists_inv.mpr
    refine ⟨v, Subtype.ext ?_⟩
    change ((z : ℤ) : S) * ↑u⁻¹ = 1
    rw [← hu, Units.mul_inv]
  let f : ℚ →+* Subring.center S := IsLocalization.lift (M := nonZeroDivisors ℤ) hunit
  exact ⟨((Subring.center S).subtype.comp f).toAlgebra'
    (fun r x => (Subring.mem_center_iff.mp (f r).property x).symm), trivial⟩

private theorem mem_integer_ideal {S : Type*} [Ring S] (n : ℕ) (x : S) :
    x ∈ Ideal.span ({(n : S)} : Set S) ↔ ∃ y : S, n • y = x := by
  rw [Ideal.mem_span_singleton']
  simp only [nsmul_eq_mul, (Nat.cast_commute n _).eq]

/-- The characteristic-zero case in which the scalar action extends to the whole rational field. -/
def H1 : Prop :=
  ∀ (S : Type) [Ring S] [IsNoetherianRing S] [IsRightNoetherianRing S] [Algebra ℚ S],
  ∀ (M : Ideal S) [M.IsTwoSided], M ≠ ⊥ →
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → M ≤ I) →
    M ^ 2 = 0 → Ring.jacobson S * M = 0 → M * Ring.jacobson S = 0 →
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → Jacobson.JacobsonConjectureFor (S ⧸ I)) →
    (¬ ∃ f : S ⧸ M →+* S, ∀ q, Ideal.Quotient.mk M (f q) = q) →
    IsNilpotent (Ring.jacobson S)

/-- If some prime is a nonunit, separate the proper ideal of elements divisible by every
positive integer in the filtration induced by the powers of the Jacobson radical. -/
def H2 : Prop :=
  ∀ (S : Type) [Ring S] [IsNoetherianRing S] [IsRightNoetherianRing S],
  ∀ (M K : Ideal S) [M.IsTwoSided] [K.IsTwoSided], M ≠ ⊥ → M ≤ K → K ≠ ⊤ →
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → M ≤ I) →
    M ^ 2 = 0 → Ring.jacobson S * M = 0 → M * Ring.jacobson S = 0 →
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → Jacobson.JacobsonConjectureFor (S ⧸ I)) →
    (¬ ∃ f : S ⧸ M →+* S, ∀ q, Ideal.Quotient.mk M (f q) = q) →
    (∀ a : ℕ, 0 < a → Function.Injective (fun x : S => a • x)) →
    (∀ x : S, x ∈ K ↔ ∀ a : ℕ, 0 < a → ∃ y : S, a • y = x) →
    (∀ a : ℕ, 0 < a → ∀ x ∈ K, ∃! y : S, y ∈ K ∧ a • y = x) →
    (∀ a : ℕ, 0 < a → Function.Injective (fun x : S ⧸ K => a • x)) →
    (∀ x : S ⧸ K, (∀ a : ℕ, 0 < a → ∃ y : S ⧸ K, a • y = x) → x = 0) →
    ∀ p : ℕ, p.Prime → ¬ IsUnit (p : S) →
      K ⊓ (⨅ n : ℕ, Ring.jacobson S ^ n) = ⊥

theorem main : H1 → H2 → OMA.R_Jacobson_jacobson_conjecture_R1_H2_R1.H2 := by
  intro rational arithmetic S _ _ _ M _ hM hmin hsq hleft hright hquot hsplit hinj hdiv
  by_cases hu : ∀ p : ℕ, p.Prime → IsUnit (p : S)
  · have hall := induction_on_primes (motive := fun a => 0 < a → IsUnit (a : S))
      (by omega) (by simp) (fun p a hp ih hpa => by
        rw [Nat.cast_mul]
        exact (hu p hp).mul (ih (Nat.pos_of_ne_zero (fun ha => by simp [ha] at hpa))))
    obtain ⟨alg, _⟩ := exists_rat_algebra hall
    let _ : Algebra ℚ S := alg
    exact rational S M hM hmin hsq hleft hright hquot hsplit
  push Not at hu
  obtain ⟨p, hp, hpnu⟩ := hu
  let P (n : {a : ℕ // 0 < a}) : Ideal S := Ideal.span ({(n.val : S)} : Set S)
  let _ (n : {a : ℕ // 0 < a}) : (P n).IsTwoSided := ⟨fun {x} r hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact Ideal.mem_span_singleton'.mpr ⟨y * r, by
      rw [mul_assoc, ← (Nat.cast_commute n.val r).eq, ← mul_assoc]⟩⟩
  let K : Ideal S := ⨅ n, P n
  let _ : K.IsTwoSided := inferInstanceAs ((⨅ n, P n).IsTwoSided)
  have hK (x : S) : x ∈ K ↔ ∀ a : ℕ, 0 < a → ∃ y : S, a • y = x := by
    rw [Ideal.mem_iInf]
    exact ⟨fun h a ha => (mem_integer_ideal a x).mp (h ⟨a, ha⟩),
      fun h a => (mem_integer_ideal a.val x).mpr (h a.val a.property)⟩
  have hMK : M ≤ K := fun {_} hx => (hK _).mpr fun a ha => by
    obtain ⟨y, hy, _⟩ := hdiv a ha _ hx
    exact ⟨y, hy.2⟩
  have hKtop : K ≠ ⊤ := by
    intro heq
    have h1 : (1 : S) ∈ K := by rw [heq]; simp
    obtain ⟨y, hy⟩ := (hK 1).mp h1 p hp.pos
    rw [nsmul_eq_mul] at hy
    exact hpnu (isUnit_iff_exists_and_exists.mpr
      ⟨⟨y, hy⟩, ⟨y, (Nat.cast_commute p y).eq.symm.trans hy⟩⟩)
  have hsat (a : ℕ) (ha : 0 < a) (x : S) (hx : a • x ∈ K) : x ∈ K := by
    apply (hK x).mpr
    intro b hb
    obtain ⟨z, hz⟩ := (hK _).mp hx (a * b) (Nat.mul_pos ha hb)
    refine ⟨z, hinj a ha ?_⟩
    change a • (b • z) = a • x
    simpa only [nsmul_eq_mul, Nat.cast_mul, mul_assoc] using hz
  have hKdiv (a : ℕ) (ha : 0 < a) (x : S) (hx : x ∈ K) :
      ∃! y : S, y ∈ K ∧ a • y = x := by
    obtain ⟨y, hy⟩ := (hK x).mp hx a ha
    exact ⟨y, ⟨hsat a ha y (hy ▸ hx), hy⟩, fun z hz => hinj a ha (hz.2.trans hy.symm)⟩
  let q := Ideal.Quotient.mk K
  have hqinj (a : ℕ) (ha : 0 < a) : Function.Injective (fun x : S ⧸ K => a • x) := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := K) x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := K) y
    have hzero : q (a • (x - y)) = 0 := by
      simpa only [map_nsmul, map_sub, nsmul_sub, sub_eq_zero] using hxy
    have hmem := hsat a ha (x - y) (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
    simpa only [map_sub, sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hqsep (x : S ⧸ K) (hx : ∀ a : ℕ, 0 < a → ∃ y : S ⧸ K, a • y = x) : x = 0 := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := K) x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (hK x).mpr
    intro a ha
    obtain ⟨y, hy⟩ := hx a ha
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := K) y
    have hz : q (x - a • y) = 0 := by
      simpa only [map_sub, map_nsmul, sub_eq_zero] using hy.symm
    obtain ⟨z, hz⟩ := (hK _).mp (Ideal.Quotient.eq_zero_iff_mem.mp hz) a ha
    exact ⟨z + y, by rw [nsmul_add, hz, sub_add_cancel]⟩
  have hsep := arithmetic S M K hM hMK hKtop hmin hsq hleft hright hquot hsplit
    hinj hK hKdiv hqinj hqsep p hp hpnu
  by_contra hn
  have hpow (n : ℕ) : M ≤ Ring.jacobson S ^ n := hmin _ (fun hz => hn ⟨n, hz⟩)
  exact hM (le_antisymm ((le_inf hMK (le_iInf hpow)).trans hsep.le) bot_le)

end OMA.R_Jacobson_jacobson_conjecture_R1_H2_R1_H2_R1
