import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Szekeres cyclic sign pairs

For a prime power 2k+1 with k odd, index the square units of the finite
field cyclically. The characters of z+1 and z−1, with the zero in the
second row repaired, have total off-peak autocorrelation −2. The basic
character identity is from the project's Paley II proof.
-/

namespace OMA_Hadamard_R1_H2

open Matrix Finset

section CharSums

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The basic character sum: `∑_c χ(c) χ(c + d) = -1` for `d ≠ 0`. -/
lemma sum_chi_mul_chi_add (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    ∑ c : F, quadraticChar F c * quadraticChar F (c + d) = -1 := by
  have h1 : ∀ c : F, quadraticChar F c * quadraticChar F (c + d) =
      quadraticChar F (1 + d * c⁻¹) - (if c = 0 then 1 else 0) := by
    intro c
    by_cases hc : c = 0
    · subst hc
      simp [quadraticChar_zero]
    · have hcd : c + d = c * (1 + d * c⁻¹) := by field_simp
      rw [hcd, map_mul, ← mul_assoc, if_neg hc, sub_zero]
      have hsq : quadraticChar F c * quadraticChar F c = 1 := by
        rw [← sq]; exact quadraticChar_sq_one hc
      rw [hsq, one_mul]
  have hbij : Function.Bijective (fun c : F => 1 + d * c⁻¹) := by
    rw [← Finite.injective_iff_bijective]
    intro a b hab
    have : d * a⁻¹ = d * b⁻¹ := by simpa using hab
    have : a⁻¹ = b⁻¹ := mul_left_cancel₀ hd this
    exact inv_injective this
  have h2 : ∑ c : F, quadraticChar F (1 + d * c⁻¹) = 0 := by
    rw [Fintype.sum_bijective _ hbij (fun c => quadraticChar F (1 + d * c⁻¹))
      (fun e => quadraticChar F e) (fun _ => rfl)]
    exact quadraticChar_sum_zero hF
  rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_sub_distrib, h2]
  simp

end CharSums
end OMA_Hadamard_R1_H2

/-
# Character identities for the Szekeres construction

The two Szekeres sequences are indexed by nonzero squares in a finite field
whose order is 3 modulo 4. Their entries are the quadratic characters of
`z + 1` and `z - 1`, with the latter's zero entry replaced by `1`.
-/

open scoped BigOperators

namespace HadamardResearch.Szekeres

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The scalar-twisted quadratic character correlation. -/
theorem twisted_character_sum (hF : ringChar F ≠ 2) {t : F} (ht : t ≠ 0)
    (ht1 : t ≠ 1) (htsquare : quadraticChar F t = 1) :
    (∑ x : F, quadraticChar F (x+1) * quadraticChar F (t*x+1)) = -1 := by
  let e : F ≃ F := (Equiv.addRight (1 : F)).symm
  calc
    _ = ∑ y : F, quadraticChar F y * quadraticChar F (t*y+(1-t)) := by
      calc
        _ = ∑ y : F, quadraticChar F (e y+1) * quadraticChar F (t*(e y)+1) :=
          (e.sum_comp _).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro y _
          congr 1 <;> dsimp [e] <;> ring_nf
    _ = ∑ y : F, quadraticChar F y * quadraticChar F t *
          quadraticChar F (y + (t⁻¹-1)) := by
      apply Finset.sum_congr rfl
      intro y _
      have hfield : t*y+(1-t) = t*(y+(t⁻¹-1)) := by field_simp
      rw [hfield, map_mul]
      ring
    _ = quadraticChar F t *
          (∑ y : F, quadraticChar F y * quadraticChar F (y+(t⁻¹-1))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = -1 := by
      have htinv : t⁻¹-1 ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr ht1)
      rw [OMA_Hadamard_R1_H2.sum_chi_mul_chi_add (F := F) (d := t⁻¹-1) hF htinv]
      rw [htsquare]
      norm_num


/-- Sum over nonzero squares and their negatives partitions the field. -/
theorem square_and_nonsquare_sum (hminus : quadraticChar F (-1) = -1) (f : F → ℤ) :
    (∑ x : F, if quadraticChar F x = 1 then f x + f (-x) else 0) =
      (∑ x : F, f x) - f 0 := by
  have hneg (x : F) : quadraticChar F (-x) = -quadraticChar F x := by
    calc
      _ = quadraticChar F ((-1)*x) := by rw [neg_one_mul]
      _ = quadraticChar F (-1) * quadraticChar F x := map_mul _ _ _
      _ = _ := by rw [hminus, neg_one_mul]
  have hreindex : (∑ x : F, if quadraticChar F x = 1 then f (-x) else 0) =
      ∑ x : F, if quadraticChar F x = -1 then f x else 0 := by
    calc
      _ = ∑ x : F, if quadraticChar F (-x) = 1 then f (-(-x)) else 0 := by
        exact (Equiv.sum_comp (Equiv.neg F)
          (fun x => if quadraticChar F x = 1 then f (-x) else 0)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        rw [hneg, neg_neg]
        have hiff : -quadraticChar F x = 1 ↔ quadraticChar F x = -1 := by omega
        simp only [hiff]
  have hs : (∑ x : F, if quadraticChar F x = 1 then f x + f (-x) else 0) =
      (∑ x : F, if quadraticChar F x = 1 then f x else 0) +
      (∑ x : F, if quadraticChar F x = -1 then f x else 0) := by
    rw [← hreindex, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : quadraticChar F x = 1 <;> simp only [h, if_true, if_false, add_zero, zero_add]
  rw [hs, ← Finset.sum_add_distrib]
  have hpoint (x : F) : (if quadraticChar F x = 1 then f x else 0) +
      (if quadraticChar F x = -1 then f x else 0) = f x - (if x = 0 then f 0 else 0) := by
    by_cases hx : x = 0
    · subst x; simp
    · rcases quadraticChar_dichotomy hx with h | h <;> norm_num [hx, h]
  simp_rw [hpoint, Finset.sum_sub_distrib]
  simp

end HadamardResearch.Szekeres

namespace HadamardResearch.Szekeres

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- First Szekeres row, indexed by the nonzero squares. -/
def firstRow (e : G →* Fˣ) (g : G) : ℤ := quadraticChar F ((e g : F) + 1)

/-- Second Szekeres row, with its unique zero entry changed to +1. -/
def secondRow (e : G →* Fˣ) (g : G) : ℤ :=
  quadraticChar F ((e g : F) - 1) + if g = 1 then 1 else 0

/-- The first row contains only signs. -/
theorem firstRow_signs (e : G →* Fˣ) (hminus : quadraticChar F (-1) = -1)
    (image : ∀ x : Fˣ, quadraticChar F (x : F) = 1 ↔ ∃ g, e g = x) (g : G) :
    firstRow e g = 1 ∨ firstRow e g = -1 := by
  have hs : quadraticChar F (e g : F) = 1 := (image _).mpr ⟨g, rfl⟩
  have hn : (e g : F) + 1 ≠ 0 := by
    intro h
    have he : (e g : F) = -1 := by linear_combination h
    rw [he, hminus] at hs
    norm_num at hs
  exact quadraticChar_dichotomy hn

/-- The second row contains only signs. -/
theorem secondRow_signs (e : G →* Fˣ) (inj : Function.Injective e) (g : G) :
    secondRow e g = 1 ∨ secondRow e g = -1 := by
  by_cases hg : g = 1
  · subst g
    simp [secondRow]
  · have hn : (e g : F) - 1 ≠ 0 := by
      intro h
      have he : e g = 1 := by
        apply Units.ext
        change (e g : F) = 1
        linear_combination h
      exact hg (inj (by simpa using he))
    rcases quadraticChar_dichotomy hn with h | h <;> simp [secondRow, hg, h]

/-- The chosen square-unit index and its negative cover all nonzero field elements. -/
theorem square_units_partition (e : G →* Fˣ) (inj : Function.Injective e)
    (image : ∀ x : Fˣ, quadraticChar F (x : F) = 1 ↔ ∃ g, e g = x)
    (hminus : quadraticChar F (-1) = -1) (f : F → ℤ) :
    (∑ g : G, (f (e g) + f (-(e g : F)))) = (∑ x : F, f x) - f 0 := by
  classical
  let emb : G ↪ F := ⟨fun g => (e g : F), fun a b h => inj (Units.ext h)⟩
  have hm : Finset.univ.map emb = Finset.univ.filter (fun x : F => quadraticChar F x = 1) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨g, rfl⟩
      exact (image _).mpr ⟨g, rfl⟩
    · intro hx
      have hn : x ≠ 0 := by
        intro he
        subst x
        simp at hx
      let u : Fˣ := Units.mk0 x hn
      obtain ⟨g, hg⟩ := (image u).mp hx
      exact ⟨g, congrArg Units.val hg⟩
  calc
    _ = ∑ x : F, if quadraticChar F x = 1 then f x + f (-x) else 0 := by
      rw [← Finset.sum_filter, ← hm, Finset.sum_map]
      rfl
    _ = _ := square_and_nonsquare_sum hminus f

/-- The two uncorrected rows have joint correlation −2, provided the
square units and their negatives partition the nonzero field. -/
theorem uncorrected_correlation (e : G →* Fˣ) (hF : ringChar F ≠ 2)
    (hminus : quadraticChar F (-1) = -1)
    (image : ∀ x : Fˣ, quadraticChar F (x : F) = 1 ↔ ∃ g, e g = x)
    (inj : Function.Injective e)
    (partition : ∀ f : F → ℤ, (∑ g : G, (f (e g) + f (-(e g : F)))) =
      (∑ x : F, f x) - f 0)
    {t : G} (ht : t ≠ 1) :
    (∑ g : G, (quadraticChar F ((e g : F)+1) * quadraticChar F ((e (t*g) : F)+1) +
      quadraticChar F ((e g : F)-1) * quadraticChar F ((e (t*g) : F)-1))) = -2 := by
  have ht0 : (e t : F) ≠ 0 := (e t).ne_zero
  have ht1 : (e t : F) ≠ 1 := by
    intro h
    have he : e t = 1 := Units.ext (by simpa using h)
    exact ht (inj (by simpa using he))
  have hts : quadraticChar F (e t : F) = 1 := (image _).mpr ⟨t, rfl⟩
  let f (x : F) : ℤ := quadraticChar F (x+1) * quadraticChar F ((e t : F)*x+1)
  have htotal := twisted_character_sum hF ht0 ht1 hts
  have hp := partition f
  have hneg (x : F) : quadraticChar F (-x) = -quadraticChar F x := by
    calc
      _ = quadraticChar F ((-1)*x) := by rw [neg_one_mul]
      _ = quadraticChar F (-1) * quadraticChar F x := map_mul _ _ _
      _ = _ := by rw [hminus, neg_one_mul]
  have hpoint (g : G) : f (e g) + f (-(e g : F)) =
      quadraticChar F ((e g : F)+1) * quadraticChar F ((e (t*g) : F)+1) +
      quadraticChar F ((e g : F)-1) * quadraticChar F ((e (t*g) : F)-1) := by
    have he : (e (t*g) : F) = (e t : F) * (e g : F) := by simp
    simp only [f, he]
    have h1 : -(e g : F)+1 = -((e g : F)-1) := by ring
    have h2 : (e t : F)*(-(e g : F))+1 = -((e t : F)*(e g : F)-1) := by ring
    rw [h1, h2, hneg, hneg]
    ring
  simp_rw [hpoint] at hp
  have hf0 : f 0 = 1 := by simp [f]
  change (∑ x : F, f x) = -1 at htotal
  rw [htotal, hf0] at hp
  rw [show (-1 : ℤ) - 1 = -2 by norm_num] at hp
  simpa only [map_mul, Units.val_mul] using hp

/-- Patching a single zero in the second row adds exactly two cross terms. -/
theorem patch_correlation (a b : G → ℤ) {t : G} (ht : t ≠ 1)
    (hbase : (∑ g : G, (a g * a (t*g) + b g * b (t*g))) = -2)
    (hcancel : b t + b t⁻¹ = 0) :
    (∑ g : G, (a g * a (t*g) +
      (b g + if g = 1 then 1 else 0) *
      (b (t*g) + if t*g = 1 then 1 else 0))) = -2 := by
  have hpoint (g : G) : a g * a (t*g) +
      (b g + if g = 1 then 1 else 0) *
      (b (t*g) + if t*g = 1 then 1 else 0) =
      (a g * a (t*g) + b g * b (t*g)) +
      (if g = 1 then b (t*g) else 0) + (if t*g = 1 then b g else 0) := by
    by_cases h1 : g = 1 <;> by_cases h2 : t*g = 1
    · subst g; simp at h2; contradiction
    · subst g; simp [ht]; ring
    · simp only [h1, h2, if_true, if_false]; ring
    · simp only [h1, h2, if_true, if_false]; ring
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hbase]
  have hfirst : (∑ g : G, if g = 1 then b (t*g) else 0) = b t := by simp
  have hsecond : (∑ g : G, if t*g = 1 then b g else 0) = b t⁻¹ := by
    simp only [mul_eq_one_iff_eq_inv', Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hfirst, hsecond]
  linarith

/-- The two corrections at the unique zero of the second sequence cancel. -/
theorem zero_corrections_cancel {t : F} (ht : t ≠ 0)
    (htsquare : quadraticChar F t = 1) (hminus : quadraticChar F (-1) = -1) :
    quadraticChar F (t-1) + quadraticChar F (t⁻¹-1) = 0 := by
  have hinv : quadraticChar F t⁻¹ = 1 := by
    have h := map_mul (quadraticChar F) t t⁻¹
    simpa [ht, htsquare] using h.symm
  have hfield : t⁻¹-1 = (-1)*t⁻¹*(t-1) := by field_simp; ring
  rw [hfield, map_mul, map_mul, hminus, hinv]
  ring

/-- Off-peak Szekeres autocorrelation over any cyclic square-unit index. -/
theorem rows_offpeak (e : G →* Fˣ) (hF : ringChar F ≠ 2)
    (hminus : quadraticChar F (-1) = -1)
    (image : ∀ x : Fˣ, quadraticChar F (x : F) = 1 ↔ ∃ g, e g = x)
    (inj : Function.Injective e)
    {t : G} (ht : t ≠ 1) :
    (∑ g : G, (firstRow e g * firstRow e (t*g) +
      secondRow e g * secondRow e (t*g))) = -2 := by
  have hc := zero_corrections_cancel (e t).ne_zero ((image _).mpr ⟨t, rfl⟩) hminus
  have hc' : quadraticChar F ((e t : F)-1) +
      quadraticChar F ((e t⁻¹ : F)-1) = 0 := by
    simpa using hc
  have hb := uncorrected_correlation e hF hminus image inj (square_units_partition e inj image hminus) ht
  exact patch_correlation (fun g => quadraticChar F ((e g : F)+1))
    (fun g => quadraticChar F ((e g : F)-1)) ht hb hc'

end HadamardResearch.Szekeres

/- Cyclic indexing of the square units in the field used by Szekeres. -/

open scoped BigOperators

namespace HadamardResearch.Szekeres

/-- For a field of order 2k+1, the square units form a cyclic subgroup of
order k, and its elements are exactly the units of quadratic character one. -/
theorem square_unit_index (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (card : Fintype.card F = 2*k+1) :
    ∃ e : Multiplicative (ZMod k) →* Fˣ, Function.Injective e ∧
      ∀ x : Fˣ, quadraticChar F (x : F) = 1 ↔ ∃ g, e g = x := by
  classical
  let S := (powMonoidHom 2 : Fˣ →* Fˣ).range
  have hu : Nat.card Fˣ = 2*k := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, card]
    omega
  have hs : Nat.card S = k := by
    change Nat.card (powMonoidHom 2 : Fˣ →* Fˣ).range = k
    rw [IsCyclic.card_powMonoidHom_range, hu, Nat.gcd_eq_right (dvd_mul_right 2 k)]
    omega
  obtain ⟨g, gen⟩ := IsCyclic.exists_generator (α := S)
  let e : Multiplicative (ZMod k) ≃* S := zmodMulEquivOfGenerator gen hs
  refine ⟨S.subtype.comp e.toMonoidHom, Subtype.val_injective.comp e.injective, ?_⟩
  intro x
  rw [quadraticChar_one_iff_isSquare x.ne_zero]
  constructor
  · rintro ⟨y, hy⟩
    have hne : y ≠ 0 := by
      rintro rfl
      exact x.ne_zero (by simpa using hy)
    have mem : x ∈ S := by
      refine ⟨Units.mk0 y hne, Units.ext ?_⟩
      change y^2 = (x : F)
      simpa [pow_two] using hy.symm
    exact ⟨e.symm ⟨x,mem⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨v, hv⟩ := (e j).property
    exact ⟨(v : F), by
      change ((e j).val : F) = (v : F)*(v : F)
      simpa [pow_two] using congrArg Units.val hv.symm⟩

/-- Instantiate the cyclic square index in an odd prime-power field of order
2k+1. This also applies to the singleton cyclic group at k=1. -/
theorem with_szekeres_field {k : ℕ} {P : Prop} (odd : Odd k) (power : IsPrimePow (2*k+1))
    (build : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → quadraticChar F (-1) = -1 →
      ∀ e : Multiplicative (ZMod k) →* Fˣ, Function.Injective e →
      (∀ x : Fˣ, quadraticChar F (x : F) = 1 ↔ ∃ g, e g = x) → P) : P := by
  classical
  obtain ⟨p, n, prime, pos, he⟩ := (isPrimePow_nat_iff _).mp power
  let : Fact p.Prime := ⟨prime⟩
  let F := GaloisField p n
  let : Fintype F := Fintype.ofFinite F
  have size : Fintype.card F = 2*k+1 := by
    rw [← Nat.card_eq_fintype_card, ← he]
    exact GaloisField.card p n pos.ne'
  have hchar : ringChar F ≠ 2 := by
    intro hh
    have even := FiniteField.even_card_of_char_two hh
    rw [size] at even
    omega
  have hm : quadraticChar F (-1) = -1 := by
    apply quadraticChar_neg_one_iff_not_isSquare.mpr
    rw [FiniteField.isSquare_neg_one_iff, size]
    obtain ⟨j,hj⟩ := odd
    omega
  obtain ⟨e,inj,image⟩ := square_unit_index F size
  exact build F hchar hm e inj image


/-- Pass from multiplicative indexing of the two character rows to the
additive cyclic indexing and real coefficients used by the matrix theorem. -/
theorem real_cyclic_pair (u : ℕ)
    (a b : Multiplicative (ZMod (u+1)) → ℤ)
    (ha : ∀ g, a g = 1 ∨ a g = -1) (hb : ∀ g, b g = 1 ∨ b g = -1)
    (off : ∀ t ≠ 1, (∑ g, a g * a (g*t)) + (∑ g, b g * b (g*t)) = -2) :
    ∃ A B : ZMod (u+1) → ℝ, (∀ x, A x = 1 ∨ A x = -1) ∧
      (∀ x, B x = 1 ∨ B x = -1) ∧ ∀ t,
      (∑ x, A x * A (x+t)) + (∑ x, B x * B (x+t)) =
        if t = 0 then 2 * ((u+1 : ℕ) : ℝ) else -2 := by
  let A (x : ZMod (u+1)) : ℝ := (a (Multiplicative.ofAdd x) : ℝ)
  let B (x : ZMod (u+1)) : ℝ := (b (Multiplicative.ofAdd x) : ℝ)
  have signsA (x) : A x = 1 ∨ A x = -1 := by
    rcases ha (Multiplicative.ofAdd x) with h | h <;> simp [A, h]
  have signsB (x) : B x = 1 ∨ B x = -1 := by
    rcases hb (Multiplicative.ofAdd x) with h | h <;> simp [B, h]
  refine ⟨A,B,signsA,signsB,?_⟩
  intro t
  by_cases ht : t = 0
  · subst t
    have aa (x) : A x * A x = 1 := by rcases signsA x with h | h <;> simp [h]
    have bb (x) : B x * B x = 1 := by rcases signsB x with h | h <;> simp [h]
    simp [aa,bb,ZMod.card,two_mul]
  · rw [if_neg ht]
    have h := off (Multiplicative.ofAdd t) ht
    have transport (f : Multiplicative (ZMod (u+1)) → ℤ) :
        (∑ x : ZMod (u+1), f (Multiplicative.ofAdd x) * f (Multiplicative.ofAdd (x+t))) =
          ∑ g, f g * f (g * Multiplicative.ofAdd t) :=
      Equiv.sum_comp Multiplicative.ofAdd (fun g => f g * f (g * Multiplicative.ofAdd t))
    rw [← transport a, ← transport b] at h
    dsimp [A,B]
    exact_mod_cast h

end HadamardResearch.Szekeres

open HadamardResearch.Szekeres in
theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro u odd power
  apply with_szekeres_field odd power
  intro F _ _ _ hF hminus e inj image
  apply real_cyclic_pair u (firstRow e) (secondRow e)
    (firstRow_signs e hminus image) (secondRow_signs e inj)
  intro t ht
  simpa only [Finset.sum_add_distrib, mul_comm t] using rows_offpeak e hF hminus image inj ht
