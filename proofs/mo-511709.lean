import OMAStatements.S_mo_511709

namespace OMA511709Disproof

open OMA.S_mo_511709
open scoped Polynomial

universe u

abbrev Q : Type u := ULift.{u} ℚ
abbrev Ω : Type u := AlgebraicClosure Q

private instance : CharZero Q.{u} :=
  ⟨fun _ _ h => Nat.cast_injective (congrArg ULift.down h)⟩

private instance : CharZero Ω.{u} :=
  ⟨fun m n h => Nat.cast_injective (by
    have h1 : algebraMap Q.{u} Ω.{u} (m : Q.{u}) = algebraMap Q.{u} Ω.{u} (n : Q.{u}) := by
      simpa only [map_natCast] using h
    exact congrArg ULift.down ((algebraMap Q.{u} Ω.{u}).injective h1))⟩

private lemma charZero_subfield (K : Subfield Ω.{u}) : CharZero K :=
  ⟨fun _ _ h => Nat.cast_injective (congrArg Subtype.val h)⟩

private noncomputable def ζ : ℕ → Ω
  | 0 => 1
  | 1 => -1
  | n + 2 => (IsAlgClosed.exists_pow_nat_eq (ζ (n + 1)) (by norm_num : 0 < 2)).choose

private lemma ζ_zero : ζ.{u} 0 = 1 := rfl
private lemma ζ_one : ζ.{u} 1 = -1 := rfl

private lemma ζ_sq (n : ℕ) (hn : 1 ≤ n) : ζ.{u} (n + 1) ^ 2 = ζ.{u} n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (IsAlgClosed.exists_pow_nat_eq (ζ.{u} (k + 1)) (by norm_num : 0 < 2)).choose_spec

private lemma ζ_pow_two_pow (n : ℕ) : ζ.{u} n ^ (2 ^ n) = 1 := by
  induction n with
  | zero => simp [ζ_zero]
  | succ n ih =>
    rcases n with _ | m
    · simp [ζ_one]
    · rw [pow_succ', pow_mul, ζ_sq (m + 1) (Nat.succ_le_succ (Nat.zero_le m)), ih]

private lemma ζ_pow_half (n : ℕ) (hn : 1 ≤ n) : ζ.{u} n ^ (2 ^ (n - 1)) = -1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => simp [ζ_one]
  | succ k ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ', pow_mul, ζ_sq (k + 1) (Nat.succ_le_succ (Nat.zero_le k)), ih]

private lemma ζ_ne_zero (n : ℕ) : ζ.{u} n ≠ 0 := by
  intro h
  have h1 := ζ_pow_two_pow.{u} n
  rw [h, zero_pow (pow_ne_zero n two_ne_zero)] at h1
  exact zero_ne_one h1

private lemma ζ_pow_shift (j k : ℕ) (hk : 1 ≤ k) (hjk : k ≤ j) :
    ζ.{u} j ^ (2 ^ (j - k)) = ζ.{u} k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  simp only [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', pow_mul, ← Nat.add_assoc,
      ζ_sq (k + d) (le_trans hk (Nat.le_add_right k d)), ih]

private lemma orderOf_ζ (n : ℕ) : orderOf (ζ.{u} n) = 2 ^ n := by
  rcases n with _ | m
  · simp [ζ_zero]
  · refine orderOf_eq_prime_pow ?_ (ζ_pow_two_pow.{u} (m + 1))
    have h := ζ_pow_half.{u} (m + 1) (Nat.succ_pos m)
    simp only [Nat.add_sub_cancel] at h
    rw [h]
    intro hneg
    have h2 : (2 : Ω.{u}) = 0 := by linear_combination -hneg
    exact two_ne_zero h2

/-! ### Step 1: `ζ 3 ∉ Q(ζ 2)` and maximal subfield `K` via Zorn's Lemma -/

private lemma q_ne_neg_one_sq (a : ℚ) : a ^ 2 ≠ -1 := by
  intro h
  have h0 : (0 : ℚ) ≤ a ^ 2 := sq_nonneg a
  linarith

private lemma ζ2_not_in_range : ζ.{u} 2 ∉ Set.range (algebraMap Q.{u} Ω.{u}) := by
  rintro ⟨⟨a⟩, ha⟩
  have hsq : (algebraMap Q.{u} Ω.{u} ⟨a⟩) ^ 2 = -1 := by
    rw [ha, ζ_sq 1 le_rfl, ζ_one]
  rw [← map_pow] at hsq
  have hneg : (-1 : Ω.{u}) = algebraMap Q.{u} Ω.{u} (-1) := by simp
  rw [hneg] at hsq
  have hinj := (algebraMap Q.{u} Ω.{u}).injective hsq
  have hq : a ^ 2 = -1 := congrArg ULift.down hinj
  exact q_ne_neg_one_sq a hq

private lemma q_two_mul_sq_ne_one (a : ℚ) : 2 * a ^ 2 ≠ 1 := by
  intro h
  have hsq : (a.num : ℤ) ^ 2 * 2 = (a.den : ℤ) ^ 2 := by
    have hden : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have h1 : (a : ℚ) = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
    rw [h1] at h
    field_simp [hden] at h
    exact_mod_cast (by linarith : ((a.num : ℚ) ^ 2 * 2) = (a.den : ℚ) ^ 2)
  have hnat : a.num.natAbs ^ 2 * 2 = a.den ^ 2 := by
    have := congrArg Int.natAbs hsq
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hdvd : 2 ∣ a.den ^ 2 := ⟨a.num.natAbs ^ 2, by linarith⟩
  have h2den : 2 ∣ a.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd
  obtain ⟨k, hk⟩ := h2den
  rw [hk] at hnat
  have hdvd2 : 2 ∣ a.num.natAbs ^ 2 := ⟨k ^ 2, by linarith⟩
  have h2num : 2 ∣ a.num.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd2
  have hcop : Nat.Coprime a.num.natAbs a.den := a.reduced
  have h2dvd1 : 2 ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd h2num (hk ▸ dvd_mul_right 2 k)
  omega

private def Qi : Subfield Ω.{u} where
  carrier := {x : Ω.{u} | ∃ a b : Q.{u}, x = algebraMap Q.{u} Ω.{u} a + algebraMap Q.{u} Ω.{u} b * ζ.{u} 2}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    simp only [map_add]; ring
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨-a, -b, ?_⟩
    simp only [map_neg]; ring
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
    have hsq : ζ.{u} 2 ^ 2 = -1 := by rw [ζ_sq 1 le_rfl, ζ_one]
    simp only [map_sub, map_add, map_mul]
    linear_combination (algebraMap Q.{u} Ω.{u} b₁ * algebraMap Q.{u} Ω.{u} b₂) * hsq
  inv_mem' := by
    rintro x ⟨⟨a⟩, ⟨b⟩, rfl⟩
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩
      refine ⟨0, 0, ?_⟩
      change (algebraMap Q.{u} Ω.{u} 0 + algebraMap Q.{u} Ω.{u} 0 * ζ.{u} 2)⁻¹ = _
      simp
    · have hden : a ^ 2 + b ^ 2 ≠ 0 := by
        intro h
        have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        exact h0 ⟨ha, hb⟩
      let d : Q.{u} := ⟨a ^ 2 + b ^ 2⟩
      have hd_ne : algebraMap Q.{u} Ω.{u} d ≠ 0 := by
        intro h
        have : d = 0 := (algebraMap Q.{u} Ω.{u}).injective (by simpa using h)
        exact hden (congrArg ULift.down this)
      refine ⟨⟨a / (a ^ 2 + b ^ 2)⟩, ⟨-b / (a ^ 2 + b ^ 2)⟩, ?_⟩
      have hsq : ζ.{u} 2 ^ 2 = -1 := by rw [ζ_sq 1 le_rfl, ζ_one]
      have hprod : (algebraMap Q.{u} Ω.{u} ⟨a⟩ + algebraMap Q.{u} Ω.{u} ⟨b⟩ * ζ.{u} 2) *
          (algebraMap Q.{u} Ω.{u} ⟨a / (a ^ 2 + b ^ 2)⟩ +
            algebraMap Q.{u} Ω.{u} ⟨-b / (a ^ 2 + b ^ 2)⟩ * ζ.{u} 2) = 1 := by
        have h1 : (⟨a / (a ^ 2 + b ^ 2)⟩ : Q.{u}) = ⟨a⟩ * d⁻¹ := by
          ext; change a / (a ^ 2 + b ^ 2) = a * (a ^ 2 + b ^ 2)⁻¹; rw [div_eq_mul_inv]
        have h2 : (⟨-b / (a ^ 2 + b ^ 2)⟩ : Q.{u}) = -(⟨b⟩ * d⁻¹) := by
          ext; change -b / (a ^ 2 + b ^ 2) = -(b * (a ^ 2 + b ^ 2)⁻¹); ring
        have h3 : (⟨a⟩ : Q.{u}) ^ 2 + (⟨b⟩ : Q.{u}) ^ 2 = d := by
          ext; rfl
        rw [h1, h2, map_neg, map_mul, map_mul, map_inv₀]
        have h3' : algebraMap Q.{u} Ω.{u} ⟨a⟩ ^ 2 + algebraMap Q.{u} Ω.{u} ⟨b⟩ ^ 2 =
            algebraMap Q.{u} Ω.{u} d := by
          rw [← map_pow, ← map_pow, ← map_add, h3]
        field_simp [hd_ne]
        linear_combination -(algebraMap Q.{u} Ω.{u} ⟨b⟩) ^ 2 * hsq + h3'
      exact inv_eq_of_mul_eq_one_right hprod

private lemma ζ2_mem_Qi : ζ.{u} 2 ∈ Qi.{u} :=
  ⟨0, 1, by simp⟩

private lemma ζ3_not_mem_Qi : ζ.{u} 3 ∉ Qi.{u} := by
  rintro ⟨⟨a⟩, ⟨b⟩, hab⟩
  have hsq : ζ.{u} 3 ^ 2 = ζ.{u} 2 := ζ_sq 2 (by norm_num)
  have hsq2 : ζ.{u} 2 ^ 2 = -1 := by rw [ζ_sq 1 le_rfl, ζ_one]
  rw [hab] at hsq
  have hlin : algebraMap Q.{u} Ω.{u} ⟨a ^ 2 - b ^ 2⟩ +
      algebraMap Q.{u} Ω.{u} ⟨2 * a * b - 1⟩ * ζ.{u} 2 = 0 := by
    have h1 : algebraMap Q.{u} Ω.{u} ⟨a ^ 2 - b ^ 2⟩ =
        algebraMap Q.{u} Ω.{u} ⟨a⟩ ^ 2 - algebraMap Q.{u} Ω.{u} ⟨b⟩ ^ 2 := by
      rw [← map_pow, ← map_pow, ← map_sub]; rfl
    have h2 : algebraMap Q.{u} Ω.{u} ⟨2 * a * b - 1⟩ =
        2 * algebraMap Q.{u} Ω.{u} ⟨a⟩ * algebraMap Q.{u} Ω.{u} ⟨b⟩ - 1 := by
      have : (⟨2 * a * b - 1⟩ : Q.{u}) = 2 * ⟨a⟩ * ⟨b⟩ - 1 := by ext; rfl
      rw [this, map_sub, map_mul, map_mul, map_ofNat, map_one]
    rw [h1, h2]
    linear_combination hsq - (algebraMap Q.{u} Ω.{u} ⟨b⟩) ^ 2 * hsq2
  by_cases hcoef : 2 * a * b - 1 = 0
  · have hzero : algebraMap Q.{u} Ω.{u} ⟨a ^ 2 - b ^ 2⟩ = 0 := by
      have h0' : (⟨2 * a * b - 1⟩ : Q.{u}) = 0 := by ext; exact hcoef
      rw [h0', map_zero, zero_mul, add_zero] at hlin
      exact hlin
    have hab_sq : a ^ 2 - b ^ 2 = 0 := by
      have : (⟨a ^ 2 - b ^ 2⟩ : Q.{u}) = 0 := (algebraMap Q.{u} Ω.{u}).injective (by simpa using hzero)
      exact congrArg ULift.down this
    have hab1 : 2 * a * b = 1 := by linarith
    have ha_eq_b : a = b ∨ a = -b := sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
    rcases ha_eq_b with rfl | rfl
    · exact q_two_mul_sq_ne_one a (by linarith)
    · have : 2 * b ^ 2 = -1 := by linarith
      nlinarith [sq_nonneg b]
  · have hne : algebraMap Q.{u} Ω.{u} ⟨2 * a * b - 1⟩ ≠ 0 := by
      intro h
      have : (⟨2 * a * b - 1⟩ : Q.{u}) = 0 := (algebraMap Q.{u} Ω.{u}).injective (by simpa using h)
      exact hcoef (congrArg ULift.down this)
    apply ζ2_not_in_range.{u}
    refine ⟨⟨-(a ^ 2 - b ^ 2) / (2 * a * b - 1)⟩, ?_⟩
    have hdiv : (⟨-(a ^ 2 - b ^ 2) / (2 * a * b - 1)⟩ : Q.{u}) =
        -⟨a ^ 2 - b ^ 2⟩ / ⟨2 * a * b - 1⟩ := by ext; rfl
    rw [hdiv, map_div₀, map_neg]
    rw [div_eq_iff hne]
    linear_combination -hlin

private lemma exists_max_subfield :
    ∃ K : Subfield Ω.{u}, ζ.{u} 2 ∈ K ∧ ζ.{u} 3 ∉ K ∧
      ∀ E : Subfield Ω.{u}, K ≤ E → ζ.{u} 3 ∉ E → E = K := by
  let S : Set (Subfield Ω.{u}) := {E | ζ.{u} 2 ∈ E ∧ ζ.{u} 3 ∉ E}
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ≤ ub := by
    intro c hc hch
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨Qi.{u}, ⟨ζ2_mem_Qi.{u}, ζ3_not_mem_Qi.{u}⟩, by simp⟩
    · let U : Subfield Ω.{u} :=
        { carrier := ⋃ E ∈ c, (E : Set Ω.{u})
          zero_mem' := by
            obtain ⟨E, hEc⟩ := hne
            exact Set.mem_biUnion hEc E.zero_mem
          one_mem' := by
            obtain ⟨E, hEc⟩ := hne
            exact Set.mem_biUnion hEc E.one_mem
          add_mem' := by
            intro x y hx hy
            rcases Set.mem_iUnion₂.mp hx with ⟨E₁, hE₁, hx₁⟩
            rcases Set.mem_iUnion₂.mp hy with ⟨E₂, hE₂, hy₂⟩
            rcases hch.total hE₁ hE₂ with hle | hle
            · exact Set.mem_biUnion hE₂ (E₂.add_mem (hle hx₁) hy₂)
            · exact Set.mem_biUnion hE₁ (E₁.add_mem hx₁ (hle hy₂))
          neg_mem' := by
            intro x hx
            rcases Set.mem_iUnion₂.mp hx with ⟨E, hE, hxE⟩
            exact Set.mem_biUnion hE (E.neg_mem hxE)
          mul_mem' := by
            intro x y hx hy
            rcases Set.mem_iUnion₂.mp hx with ⟨E₁, hE₁, hx₁⟩
            rcases Set.mem_iUnion₂.mp hy with ⟨E₂, hE₂, hy₂⟩
            rcases hch.total hE₁ hE₂ with hle | hle
            · exact Set.mem_biUnion hE₂ (E₂.mul_mem (hle hx₁) hy₂)
            · exact Set.mem_biUnion hE₁ (E₁.mul_mem hx₁ (hle hy₂))
          inv_mem' := by
            intro x hx
            rcases Set.mem_iUnion₂.mp hx with ⟨E, hE, hxE⟩
            exact Set.mem_biUnion hE (E.inv_mem hxE) }
      refine ⟨U, ⟨?_, ?_⟩, fun E hE x hx => Set.mem_biUnion hE hx⟩
      · obtain ⟨E, hEc⟩ := hne
        exact Set.mem_biUnion hEc (hc hEc).1
      · intro h3
        rcases Set.mem_iUnion₂.mp h3 with ⟨E, hEc, h3E⟩
        exact (hc hEc).2 h3E
  obtain ⟨K, hKS, hmax⟩ := zorn_le₀ S hchain
  exact ⟨K, hKS.1, hKS.2, fun E hKE h3E => le_antisymm (hmax ⟨hKE hKS.1, h3E⟩ hKE) hKE⟩

/-! ### Step 2: `¬ ListedClass K` -/

private lemma not_listedClass {K : Subfield Ω.{u}} (h2 : ζ.{u} 2 ∈ K) (h3 : ζ.{u} 3 ∉ K) :
    ¬ ListedClass K := by
  rintro (hAlg | hReal | hFin)
  · -- Not algebraically closed: `ζ 2` has no square root in `K`
    obtain ⟨x, hx⟩ := @IsAlgClosed.exists_pow_nat_eq K _ hAlg ⟨ζ.{u} 2, h2⟩ 2 (by norm_num)
    have hx' : (x : Ω.{u}) ^ 2 = (ζ.{u} 3) ^ 2 := by
      have := congrArg Subtype.val hx
      simpa [ζ_sq 2 (by norm_num)] using this
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx' with h | h
    · exact h3 (h ▸ x.2)
    · have : ζ.{u} 3 = -((x : Ω.{u})) := by rw [h, neg_neg]
      exact h3 (this ▸ K.neg_mem x.2)
  · -- Not real closed: `-1 = (ζ 2)^2` is a square in `K`
    have : IsRealClosed K := hReal
    have hsq : IsSquare (-1 : K) := ⟨⟨ζ.{u} 2, h2⟩, by
      ext
      change -1 = ζ.{u} 2 * ζ.{u} 2
      rw [← sq, ζ_sq 1 le_rfl, ζ_one]⟩
    exact IsSemireal.not_isSumSq_neg_one (R := K) hsq.isSumSq
  · -- Not algebraic over a finite field: `K` has characteristic 0
    rcases hFin with ⟨F, hF, hFinF, hAlgFK, _⟩
    let _ := hF
    let _ := hFinF
    let _ := hAlgFK
    have hchar : ringChar F ≠ 0 := by
      intro h0
      have : CharP F 0 := h0 ▸ ringChar.charP F
      have : CharZero F := CharP.charP_to_charZero F
      exact not_finite F
    have hcastF : ((ringChar F : ℕ) : F) = 0 := ringChar.Nat.cast_ringChar
    have hcastΩ : ((ringChar F : ℕ) : Ω.{u}) = 0 := by
      have h1 := congrArg (K.subtype.comp (algebraMap F K)) hcastF
      simpa only [map_natCast, map_zero] using h1
    exact hchar (Nat.cast_eq_zero.mp hcastΩ)

/-! ### Step 3: Quigley's Theorem & 2-adic order of `5 mod 8` -/

private lemma cyclic_and_pow_two_of_unique_max {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hH_index : H.index = 2)
    (hH_uniq : ∀ S : Subgroup G, S ≠ ⊤ → S ≤ H) :
    IsCyclic G ∧ ∃ m : ℕ, Nat.card G = 2 ^ m := by
  have : Fintype G := Fintype.ofFinite G
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.index_top] at hH_index
    omega
  have hex : ∃ g : G, g ∉ H := by
    by_contra hall
    push Not at hall
    exact hH_ne_top (eq_top_iff.mpr fun g _ => hall g)
  obtain ⟨g, hg⟩ := hex
  have hgen : Subgroup.zpowers g = ⊤ := by
    by_contra hne
    exact hg (hH_uniq _ hne (Subgroup.mem_zpowers g))
  have hcyc : IsCyclic G := ⟨⟨g, fun x => by
    have hx : x ∈ Subgroup.zpowers g := hgen ▸ Subgroup.mem_top x
    exact Subgroup.mem_zpowers_iff.mp hx⟩⟩
  refine ⟨hcyc, ?_⟩
  have hcard_pos : 0 < Nat.card G := Nat.card_pos
  have hcard_top : Nat.card (⊤ : Subgroup G) = Nat.card G :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
  have hprime_eq_two : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 := by
    intro p hp hdvd
    have hord : orderOf g = Nat.card G := by
      rw [← Nat.card_zpowers, hgen, hcard_top]
    have hp_ord : p ∣ orderOf g := hord ▸ hdvd
    let S : Subgroup G := Subgroup.zpowers (g ^ p)
    have hS_card : Nat.card S = Nat.card G / p := by
      rw [Nat.card_zpowers, orderOf_pow' g hp.ne_zero, hord,
        Nat.gcd_eq_right hdvd]
    have hS_ne_top : S ≠ ⊤ := by
      intro htop
      rw [htop, hcard_top] at hS_card
      have : Nat.card G / p < Nat.card G := Nat.div_lt_self hcard_pos hp.one_lt
      omega
    have hS_le_H : S ≤ H := hH_uniq S hS_ne_top
    have hS_index : S.index = p := by
      have hmul := S.index_mul_card
      rw [hS_card] at hmul
      have hdiv : p * (Nat.card G / p) = Nat.card G := Nat.mul_div_cancel' hdvd
      have hpos : 0 < Nat.card G / p := Nat.div_pos (Nat.le_of_dvd hcard_pos hdvd) hp.pos
      exact Nat.eq_of_mul_eq_mul_right hpos (hmul.trans hdiv.symm)
    have h2_dvd_p : 2 ∣ p := by
      rw [← hH_index, ← hS_index]
      exact Subgroup.index_dvd_of_le hS_le_H
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2_dvd_p).symm
  refine ⟨(Nat.card G).factorization 2, ?_⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hcard_pos.ne']
  rw [Finsupp.prod]
  have hsub : (Nat.card G).factorization.support ⊆ {2} := by
    intro p hp
    simp only [Finset.mem_singleton]
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact hprime_eq_two p hp.1 hp.2.1
  by_cases h2 : 2 ∈ (Nat.card G).factorization.support
  · rw [Finset.prod_subset hsub (fun x hx hxnot => by
      simp only [Finset.mem_singleton] at hx
      exact absurd (hx ▸ h2) hxnot)]
    simp
  · have hemp : (Nat.card G).factorization.support = ∅ := by
      ext p
      simp only [Finset.notMem_empty, iff_false]
      intro hp
      have := hsub hp
      simp only [Finset.mem_singleton] at this
      exact h2 (this ▸ hp)
    rw [hemp, Finset.prod_empty, Finsupp.notMem_support_iff.mp h2, pow_zero]

private lemma mod_pow_two_of_mod_eight {a : ℕ} (ha : a % 8 = 5) (r : ℕ) :
    a ^ (2 ^ r) % 2 ^ (r + 3) = 1 + 2 ^ (r + 2) := by
  induction r with
  | zero => simpa using ha
  | succ r ih =>
    have hdiv : a ^ (2 ^ r) = 2 ^ (r + 3) * (a ^ (2 ^ r) / 2 ^ (r + 3)) + (1 + 2 ^ (r + 2)) := by
      have := Nat.div_add_mod (a ^ (2 ^ r)) (2 ^ (r + 3))
      omega
    set q := a ^ (2 ^ r) / 2 ^ (r + 3)
    have hsq : a ^ (2 ^ (r + 1)) = (a ^ (2 ^ r)) ^ 2 := by rw [pow_succ, pow_mul]
    rw [hsq, hdiv]
    have hmul : (2 ^ (r + 3) * q + (1 + 2 ^ (r + 2))) ^ 2 =
        1 + 2 ^ (r + 3) + 2 ^ (r + 4) *
          (2 ^ (r + 2) * q ^ 2 + q + 2 ^ (r + 2) * q + 2 ^ r) := by
      rw [show 2 ^ (r + 4) = 16 * 2 ^ r by rw [pow_add]; ring,
          show 2 ^ (r + 3) = 8 * 2 ^ r by rw [pow_add]; ring,
          show 2 ^ (r + 2) = 4 * 2 ^ r by rw [pow_add]; ring]
      ring
    rw [hmul, Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have h4 : 2 ^ (r + 4) = 2 * 2 ^ (r + 3) := by rw [pow_succ']
    have hpos : 1 < 2 ^ (r + 3) := by
      calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (r + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

private lemma cyclic_unique_index_two {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (H₁ H₂ : Subgroup G) (h₁ : H₁.index = 2) (h₂ : H₂.index = 2) : H₁ = H₂ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hcard_top : Nat.card (⊤ : Subgroup G) = Nat.card G :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
  have hsq : ∀ H : Subgroup G, H.index = 2 → H = Subgroup.zpowers (g ^ 2) := by
    intro H hH
    have hmem : g ^ 2 ∈ H := by
      have : H.Normal := Subgroup.normal_of_index_eq_two hH
      have : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
      have hcard : Nat.card (G ⧸ H) = 2 := hH
      have hpow : (QuotientGroup.mk (s := H) g) ^ 2 = 1 := by
        rw [← hcard, Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      rw [← QuotientGroup.mk_pow] at hpow
      exact (QuotientGroup.eq_one_iff (g ^ 2)).mp hpow
    have hle : Subgroup.zpowers (g ^ 2) ≤ H := by
      rw [Subgroup.zpowers_le]; exact hmem
    have hgen_top : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ => hg x
    have hord_g : orderOf g = Nat.card G := by
      rw [← Nat.card_zpowers, hgen_top, hcard_top]
    have h2_dvd : 2 ∣ Nat.card G := by
      rw [← hH]; exact Subgroup.index_dvd_card H
    have hcard_sq : Nat.card (Subgroup.zpowers (g ^ 2)) = Nat.card G / 2 := by
      rw [Nat.card_zpowers, orderOf_pow' g two_ne_zero, hord_g, Nat.gcd_eq_right h2_dvd]
    have hcard_H : Nat.card H = Nat.card G / 2 := by
      have hmul := H.index_mul_card
      rw [hH] at hmul
      omega
    exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_H, hcard_sq])).symm
  rw [hsq H₁ h₁, hsq H₂ h₂]

/-! ### Step 4: Applying Quigley's theorem to finite Galois extensions of `K` in `Ω` -/

private lemma fixingSubgroup_index_eq_finrank {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (L : IntermediateField F E) :
    L.fixingSubgroup.index = Module.finrank F L := by
  have hcard := L.fixingSubgroup.index_mul_card
  rw [IsGalois.card_fixingSubgroup_eq_finrank, IsGalois.card_aut_eq_finrank F E] at hcard
  have hmul := Module.finrank_mul_finrank F L E
  have hpos : 0 < Module.finrank L E := Module.finrank_pos
  exact Nat.eq_of_mul_eq_mul_right hpos (hcard.trans hmul.symm)

private lemma galois_over_K_cyclic_pow_two {K : Subfield Ω.{u}}
    (h2 : ζ.{u} 2 ∈ K) (h3 : ζ.{u} 3 ∉ K)
    (hmax : ∀ E : Subfield Ω.{u}, K ≤ E → ζ.{u} 3 ∉ E → E = K)
    (M : IntermediateField K Ω.{u}) [FiniteDimensional K M] [IsGalois K M] :
    IsCyclic (M ≃ₐ[K] M) ∧ ∃ m : ℕ, Module.finrank K M = 2 ^ m := by
  by_cases hM : Module.finrank K M = 1
  · refine ⟨?_, 0, by simpa using hM⟩
    have hcard : Nat.card (M ≃ₐ[K] M) = 1 := by
      rw [IsGalois.card_aut_eq_finrank K M, hM]
    have : Subsingleton (M ≃ₐ[K] M) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact isCyclic_of_subsingleton
  · have hK_lt_M : K < M.toSubfield := by
      refine lt_of_le_of_ne (fun x hx => M.algebraMap_mem ⟨x, hx⟩) ?_
      intro heq
      apply hM
      have htop : M = ⊥ := by
        ext x
        constructor
        · intro hx
          have hxK : x ∈ K := heq ▸ hx
          exact ⟨⟨x, hxK⟩, rfl⟩
        · rintro ⟨⟨y, hy⟩, rfl⟩
          exact M.algebraMap_mem ⟨y, hy⟩
      rw [htop]
      exact IntermediateField.finrank_bot
    have hζ3M : ζ.{u} 3 ∈ M := by
      by_contra hnot
      exact ne_of_lt hK_lt_M (hmax M.toSubfield (le_of_lt hK_lt_M) hnot).symm
    let z3 : M := ⟨ζ.{u} 3, hζ3M⟩
    let K₁ : IntermediateField K M := IntermediateField.adjoin K {z3}
    have hK₁_deg : Module.finrank K K₁ = 2 := by
      have hroot : Polynomial.aeval z3 (Polynomial.X ^ 2 - Polynomial.C (⟨ζ.{u} 2, h2⟩ : K)) = 0 := by
        simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        apply Subtype.ext
        change ζ.{u} 3 ^ 2 - ζ.{u} 2 = 0
        rw [ζ_sq 2 (by norm_num), sub_self]
      have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (⟨ζ.{u} 2, h2⟩ : K)) := by
        refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
        · rw [Polynomial.natDegree_X_pow_sub_C]; decide
        · intro r hr
          rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr
          have hr' : (r : Ω.{u}) ^ 2 = (ζ.{u} 3) ^ 2 := by
            have := congrArg Subtype.val hr
            simpa [ζ_sq 2 (by norm_num)] using this
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr' with h | h
          · exact h3 (h ▸ r.2)
          · exact h3 ((show ζ.{u} 3 = -(r : Ω.{u}) by rw [h, neg_neg]) ▸ K.neg_mem r.2)
      have hmin : minpoly K z3 = Polynomial.X ^ 2 - Polynomial.C (⟨ζ.{u} 2, h2⟩ : K) :=
        (minpoly.eq_of_irreducible_of_monic hirr hroot
          (Polynomial.monic_X_pow_sub_C _ two_ne_zero)).symm
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral z3), hmin,
        Polynomial.natDegree_X_pow_sub_C]
    let H : Subgroup (M ≃ₐ[K] M) := K₁.fixingSubgroup
    have hH_index : H.index = 2 := by
      change K₁.fixingSubgroup.index = 2
      rw [fixingSubgroup_index_eq_finrank K₁, hK₁_deg]
    have hH_uniq : ∀ S : Subgroup (M ≃ₐ[K] M), S ≠ ⊤ → S ≤ H := by
      intro S hSne
      let F : IntermediateField K M := IntermediateField.fixedField S
      have hF_ne_bot : F ≠ ⊥ := by
        intro hbot
        apply hSne
        have h1 : F.fixingSubgroup = ⊤ := by rw [hbot, IntermediateField.fixingSubgroup_bot]
        rwa [IntermediateField.fixingSubgroup_fixedField S] at h1
      let Fsub : Subfield Ω.{u} := (F.map M.val).toSubfield
      have hK_le_Fsub : K ≤ Fsub := fun x hx =>
        ⟨algebraMap K M ⟨x, hx⟩, F.algebraMap_mem ⟨x, hx⟩, rfl⟩
      have hK_lt_Fsub : K < Fsub := by
        refine lt_of_le_of_ne hK_le_Fsub ?_
        intro heq
        apply hF_ne_bot
        ext ⟨y, hyM⟩
        constructor
        · intro hyF
          have hyK : y ∈ K := heq ▸ ⟨⟨y, hyM⟩, hyF, rfl⟩
          exact ⟨⟨y, hyK⟩, rfl⟩
        · rintro ⟨⟨x, hxK⟩, hxy⟩
          rw [← hxy]
          exact F.algebraMap_mem ⟨x, hxK⟩
      have h3Fsub : ζ.{u} 3 ∈ Fsub := by
        by_contra hnot
        exact ne_of_lt hK_lt_Fsub (hmax Fsub hK_le_Fsub hnot).symm
      have hz3F : z3 ∈ F := by
        rcases h3Fsub with ⟨w, hwF, hwval⟩
        have : w = z3 := Subtype.ext hwval
        exact this ▸ hwF
      have hK₁_le_F : K₁ ≤ F := by
        rw [IntermediateField.adjoin_le_iff]
        intro x hx
        simp only [Set.mem_singleton_iff] at hx
        exact hx ▸ hz3F
      have hord : F.fixingSubgroup ≤ K₁.fixingSubgroup :=
        fun σ hσ x => hσ ⟨x.1, hK₁_le_F x.2⟩
      rwa [IntermediateField.fixingSubgroup_fixedField S] at hord
    obtain ⟨hcyc, m, hm⟩ := cyclic_and_pow_two_of_unique_max H hH_index hH_uniq
    refine ⟨hcyc, m, ?_⟩
    rw [← IsGalois.card_aut_eq_finrank K M, hm]

private lemma isPrimitiveRoot_ζ (n : ℕ) : IsPrimitiveRoot (ζ.{u} n) (2 ^ n) := by
  rw [IsPrimitiveRoot.iff_orderOf]
  exact orderOf_ζ.{u} n

private lemma normal_K_Ω (K : Subfield Ω.{u}) : Normal K Ω.{u} := by
  have : CharZero K := charZero_subfield K
  let hQtoK : Q.{u} →+* K := (Rat.castHom K).comp (ULift.ringEquiv (R := ℚ)).toRingHom
  have hcomp : K.subtype.comp hQtoK = algebraMap Q.{u} Ω.{u} := by
    have hsub : (K.subtype.comp hQtoK).comp (ULift.ringEquiv (R := ℚ)).symm.toRingHom =
        (algebraMap Q.{u} Ω.{u}).comp (ULift.ringEquiv (R := ℚ)).symm.toRingHom :=
      Subsingleton.elim _ _
    ext ⟨q⟩
    exact RingHom.congr_fun hsub q
  have halg : Algebra.IsAlgebraic K Ω.{u} := ⟨fun x => by
    obtain ⟨p, hp_monic, hp_root⟩ := Algebra.IsIntegral.isIntegral (R := Q.{u}) x
    refine ⟨p.map hQtoK, (hp_monic.map hQtoK).ne_zero, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hsub : (algebraMap K Ω.{u}).comp hQtoK = algebraMap Q.{u} Ω.{u} := hcomp
    rw [hsub]
    exact hp_root⟩
  exact ⟨fun _ => IsAlgClosed.splits _⟩

private lemma finrank_K_adjoin_ζ_ge {K : Subfield Ω.{u}}
    (h2 : ζ.{u} 2 ∈ K) (h3 : ζ.{u} 3 ∉ K)
    (hmax : ∀ E : Subfield Ω.{u}, K ≤ E → ζ.{u} 3 ∉ E → E = K)
    (j : ℕ) (hj : 3 ≤ j) :
    2 ^ (j - 2) ≤ Module.finrank K (IntermediateField.adjoin K {ζ.{u} j}) := by
  let M : IntermediateField K Ω.{u} := IntermediateField.adjoin K {ζ.{u} j}
  have hfin : FiniteDimensional K M :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => by
      simp only [Set.mem_singleton_iff] at hx; subst hx
      exact IsIntegral.of_pow (pow_pos (by norm_num : 0 < 2) j) (by
        rw [ζ_pow_two_pow]; exact isIntegral_one))
  have : NeZero (2 ^ j) := ⟨pow_ne_zero j two_ne_zero⟩
  have : Normal K Ω.{u} := normal_K_Ω K
  have hprim : IsPrimitiveRoot (ζ.{u} j) (2 ^ j) := isPrimitiveRoot_ζ.{u} j
  have hnorm : Normal K M := by
    rw [IntermediateField.normal_iff_forall_map_le (L := Ω.{u})]
    intro σ
    rw [show M = IntermediateField.adjoin K {ζ.{u} j} from rfl,
      IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, rfl, rfl⟩
    have hpow : (σ (ζ.{u} j)) ^ (2 ^ j) = 1 := by
      rw [← map_pow, ζ_pow_two_pow, map_one]
    obtain ⟨a, _, ha⟩ := hprim.eq_pow_of_pow_eq_one hpow
    rw [← ha]
    exact pow_mem (IntermediateField.subset_adjoin K {ζ.{u} j} (Set.mem_singleton _)) a
  have : CharZero K := charZero_subfield K
  have : IsGalois K M := IsGalois.mk
  obtain ⟨hcyc, m, hm⟩ := galois_over_K_cyclic_pow_two h2 h3 hmax M
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  let zj : M := ⟨ζ.{u} j, IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩
  have hzj_pow : (g zj : Ω.{u}) ^ (2 ^ j) = 1 := by
    have : (g zj) ^ (2 ^ j) = 1 := by
      rw [← map_pow]
      have h1 : zj ^ (2 ^ j) = 1 := Subtype.ext (ζ_pow_two_pow.{u} j)
      rw [h1, map_one]
    exact congrArg Subtype.val this
  obtain ⟨a, _, ha⟩ := hprim.eq_pow_of_pow_eq_one hzj_pow
  -- Show `a % 8 = 5`
  have hζ2_mem : ζ.{u} 2 ∈ M := M.algebraMap_mem ⟨ζ.{u} 2, h2⟩
  have hζ3_mem : ζ.{u} 3 ∈ M := by
    have hsh := ζ_pow_shift.{u} j 3 (by norm_num) hj
    rw [← hsh]
    exact pow_mem (IntermediateField.subset_adjoin K _ (Set.mem_singleton _)) _
  have hg_pow_val : ∀ k : ℕ, ((g ^ k) zj : Ω.{u}) = (ζ.{u} j) ^ (a ^ k) := by
    intro k
    induction k with
    | zero => simp [zj]
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, pow_succ']
      have hgzj : g zj = zj ^ a := Subtype.ext ha.symm
      have hgk : (g ^ k) zj = zj ^ (a ^ k) := Subtype.ext ih
      rw [hgk, map_pow, hgzj, ← pow_mul]
      rfl
  have hg_ζ2 : (g ⟨ζ.{u} 2, hζ2_mem⟩ : Ω.{u}) = ζ.{u} 2 := by
    have : ⟨ζ.{u} 2, hζ2_mem⟩ = algebraMap K M ⟨ζ.{u} 2, h2⟩ := rfl
    rw [this, AlgEquiv.commutes]
    rfl
  have hζ2_eq : (⟨ζ.{u} 2, hζ2_mem⟩ : M) = zj ^ (2 ^ (j - 2)) :=
    Subtype.ext (ζ_pow_shift.{u} j 2 (by norm_num) (le_trans (by norm_num) hj)).symm
  have ha_mod4 : 4 ∣ a - 1 ∧ 1 ≤ a := by
    have hpow2 : (ζ.{u} 2) ^ a = ζ.{u} 2 := by
      calc (ζ.{u} 2) ^ a
          = ((ζ.{u} j) ^ (2 ^ (j - 2))) ^ a := by rw [ζ_pow_shift.{u} j 2 (by norm_num) (le_trans (by norm_num) hj)]
        _ = ((ζ.{u} j) ^ a) ^ (2 ^ (j - 2)) := by rw [← pow_mul, mul_comm, pow_mul]
        _ = ((g zj : Ω.{u})) ^ (2 ^ (j - 2)) := by rw [ha]
        _ = (g (zj ^ (2 ^ (j - 2))) : Ω.{u}) := by rw [map_pow]; rfl
        _ = (g ⟨ζ.{u} 2, hζ2_mem⟩ : Ω.{u}) := by rw [← hζ2_eq]
        _ = ζ.{u} 2 := hg_ζ2
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, pow_zero] at hpow2
      have hsq : (1 : Ω.{u}) = -1 := by
        calc (1 : Ω.{u}) = 1 ^ 2 := by ring
          _ = ζ.{u} 2 ^ 2 := by rw [hpow2]
          _ = -1 := by rw [ζ_sq 1 le_rfl, ζ_one]
      have h2 : (2 : Ω.{u}) = 0 := by linear_combination hsq
      exact two_ne_zero h2
    have hpow2' : (ζ.{u} 2) ^ (a - 1) = 1 := by
      have h1 : (ζ.{u} 2) ^ (a - 1) * ζ.{u} 2 = 1 * ζ.{u} 2 := by
        rw [← pow_succ, Nat.sub_add_cancel ha_pos, one_mul, hpow2]
      exact mul_right_cancel₀ (ζ_ne_zero.{u} 2) h1
    have hdvd : orderOf (ζ.{u} 2) ∣ a - 1 := orderOf_dvd_of_pow_eq_one hpow2'
    rw [orderOf_ζ.{u} 2] at hdvd
    exact ⟨by simpa using hdvd, ha_pos⟩
  have hnot_mod8 : ¬ 8 ∣ a - 1 := by
    intro hdvd8
    have hpow3 : (ζ.{u} 3) ^ a = ζ.{u} 3 := by
      have h1 : (ζ.{u} 3) ^ (a - 1) = 1 := by
        obtain ⟨c, hc⟩ := hdvd8
        rw [hc, pow_mul, show (ζ.{u} 3) ^ 8 = (ζ.{u} 3) ^ (2 ^ 3) by norm_num,
          ζ_pow_two_pow.{u} 3, one_pow]
      calc (ζ.{u} 3) ^ a = (ζ.{u} 3) ^ (a - 1) * ζ.{u} 3 := by
            rw [← pow_succ, Nat.sub_add_cancel ha_mod4.2]
        _ = ζ.{u} 3 := by rw [h1, one_mul]
    have hg_ζ3 : g ⟨ζ.{u} 3, hζ3_mem⟩ = ⟨ζ.{u} 3, hζ3_mem⟩ := by
      apply Subtype.ext
      have hζ3_eq : (⟨ζ.{u} 3, hζ3_mem⟩ : M) = zj ^ (2 ^ (j - 3)) :=
        Subtype.ext (ζ_pow_shift.{u} j 3 (by norm_num) hj).symm
      conv_lhs => rw [hζ3_eq, map_pow]
      change ((g zj : Ω.{u})) ^ (2 ^ (j - 3)) = ζ.{u} 3
      rw [← ha, ← pow_mul, mul_comm, pow_mul, ζ_pow_shift.{u} j 3 (by norm_num) hj, hpow3]
    have hfix : ∀ σ : M ≃ₐ[K] M, σ ⟨ζ.{u} 3, hζ3_mem⟩ = ⟨ζ.{u} 3, hζ3_mem⟩ := by
      intro σ
      obtain ⟨k, rfl⟩ := hg σ
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih =>
        dsimp only at ih ⊢
        rw [zpow_add_one, AlgEquiv.mul_apply, hg_ζ3, ih]
      | pred k ih =>
        dsimp only at ih ⊢
        rw [zpow_sub_one, AlgEquiv.mul_apply]
        have hginv : g⁻¹ ⟨ζ.{u} 3, hζ3_mem⟩ = ⟨ζ.{u} 3, hζ3_mem⟩ := by
          apply g.injective
          simp [hg_ζ3]
        rw [hginv, ih]
    have hmemK : (⟨ζ.{u} 3, hζ3_mem⟩ : M) ∈ IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[K] M)) :=
      fun ⟨σ, _⟩ => hfix σ
    rw [IsGalois.fixedField_top] at hmemK
    rcases hmemK with ⟨⟨x, hxK⟩, hxval⟩
    have : x = ζ.{u} 3 := congrArg Subtype.val hxval
    exact h3 (this ▸ hxK)
  have ha_mod8 : a % 8 = 5 := by
    obtain ⟨c, hc⟩ := ha_mod4.1
    omega
  -- Now show `g ^ (2 ^ (j - 3)) ≠ 1`
  have hne1 : g ^ (2 ^ (j - 3)) ≠ 1 := by
    intro h1
    have hval : ((g ^ (2 ^ (j - 3))) zj : Ω.{u}) = ζ.{u} j := by
      rw [h1]; rfl
    rw [hg_pow_val (2 ^ (j - 3))] at hval
    have ha_pos : 1 ≤ a ^ (2 ^ (j - 3)) := Nat.one_le_pow _ _ (by omega)
    have hpow_one : (ζ.{u} j) ^ (a ^ (2 ^ (j - 3)) - 1) = 1 := by
      have : (ζ.{u} j) ^ (a ^ (2 ^ (j - 3)) - 1) * ζ.{u} j = 1 * ζ.{u} j := by
        rw [← pow_succ, Nat.sub_add_cancel ha_pos, one_mul, hval]
      exact mul_right_cancel₀ (ζ_ne_zero.{u} j) this
    have hdvd : 2 ^ j ∣ a ^ (2 ^ (j - 3)) - 1 := by
      rw [← orderOf_ζ.{u} j]
      exact orderOf_dvd_of_pow_eq_one hpow_one
    have hmod := mod_pow_two_of_mod_eight ha_mod8 (j - 3)
    have hj3 : j - 3 + 3 = j := by omega
    rw [hj3] at hmod
    have hmod1 : a ^ (2 ^ (j - 3)) % 2 ^ j = 1 := by
      obtain ⟨c, hc⟩ := hdvd
      have : a ^ (2 ^ (j - 3)) = 1 + 2 ^ j * c := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 0 < 2 ^ (j - 3 + 2) := pow_pos (by norm_num) _
    omega
  -- Since `orderOf g ∣ Nat.card (M ≃ₐ[K] M) = 2 ^ m` and `g ^ (2 ^ (j - 3)) ≠ 1`,
  -- we must have `2 ^ (j - 2) ≤ 2 ^ m = Module.finrank K M`.
  have hord_dvd : orderOf g ∣ 2 ^ m := by
    rw [← hm, ← IsGalois.card_aut_eq_finrank K M]
    exact orderOf_dvd_natCard g
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hlt : j - 3 < k := by
    by_contra hle
    push Not at hle
    have hdvd : orderOf g ∣ 2 ^ (j - 3) := by
      rw [hk]; exact Nat.pow_dvd_pow 2 hle
    exact hne1 (orderOf_dvd_iff_pow_eq_one.mp hdvd)
  have hle_m : j - 2 ≤ m := by
    have hk_le : k ≤ m := by
      have : 2 ^ k ≤ 2 ^ m := by rw [← hk]; exact Nat.le_of_dvd (pow_pos (by norm_num) m) hord_dvd
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
    omega
  rw [hm]
  exact Nat.pow_le_pow_right (by norm_num) hle_m

/-! ### Step 5: `DivisibleModuloTorsion K` -/

private lemma exists_max_ζ_in_E {K : Subfield Ω.{u}}
    (h2 : ζ.{u} 2 ∈ K) (h3 : ζ.{u} 3 ∉ K)
    (hmax : ∀ E : Subfield Ω.{u}, K ≤ E → ζ.{u} 3 ∉ E → E = K)
    (E : IntermediateField K Ω.{u}) [FiniteDimensional K E] :
    ∃ k : ℕ, 2 ≤ k ∧ ζ.{u} k ∈ E ∧ ζ.{u} (k + 1) ∉ E := by
  have hbound : ∃ N : ℕ, 2 ≤ N ∧ ζ.{u} N ∉ E := by
    refine ⟨Module.finrank K E + 3, by omega, fun hmem => ?_⟩
    have hle : IntermediateField.adjoin K {ζ.{u} (Module.finrank K E + 3)} ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx; simp only [Set.mem_singleton_iff] at hx; exact hx ▸ hmem
    have hfin_le : Module.finrank K (IntermediateField.adjoin K {ζ.{u} (Module.finrank K E + 3)}) ≤
        Module.finrank K E :=
      Submodule.finrank_mono (show (IntermediateField.adjoin K {ζ.{u} (Module.finrank K E + 3)}).toSubmodule ≤
        E.toSubmodule from hle)
    have hge := finrank_K_adjoin_ζ_ge h2 h3 hmax (Module.finrank K E + 3) (by omega)
    have hsub : Module.finrank K E + 3 - 2 = Module.finrank K E + 1 := by omega
    rw [hsub] at hge
    have hpow : Module.finrank K E < 2 ^ (Module.finrank K E + 1) := by
      calc Module.finrank K E < Module.finrank K E + 1 := Nat.lt_succ_self _
      _ < 2 ^ (Module.finrank K E + 1) := Nat.lt_two_pow_self
    omega
  obtain ⟨N, hN2, hN_not⟩ := hbound
  -- Descend from N to find k ≥ 2 with ζ k ∈ E and ζ (k + 1) ∉ E
  have hbase : ζ.{u} 2 ∈ E := E.algebraMap_mem ⟨ζ.{u} 2, h2⟩
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases h2n : 2 ≤ n
    · by_cases hn_mem : ζ.{u} n ∈ E
      · exact ⟨n, h2n, hn_mem, hN_not⟩
      · exact ih h2n hn_mem
    · have hn1 : n = 1 := by omega
      subst hn1
      exact absurd hbase hN_not

private lemma mem_adjoin_of_degree_two_in_cyclic_galois {K M : Type u} [Field K] [Field M]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M] [IsCyclic (M ≃ₐ[K] M)]
    (EM : IntermediateField K M) (yM zM : M)
    (hdeg1 : Module.finrank EM (IntermediateField.adjoin EM ({yM} : Set M)) = 2)
    (hdeg2 : Module.finrank EM (IntermediateField.adjoin EM ({zM} : Set M)) = 2) :
    yM ∈ IntermediateField.adjoin EM ({zM} : Set M) := by
  have : IsGalois EM M := IsGalois.tower_top_of_isGalois K EM M
  have : FiniteDimensional EM M := Module.Finite.of_restrictScalars_finite K EM M
  have : IsCyclic (M ≃ₐ[EM] M) := by
    let emb : (M ≃ₐ[EM] M) →* (M ≃ₐ[K] M) :=
      { toFun := fun σ => σ.restrictScalars K
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hinj : Function.Injective emb := fun σ τ h => by
      ext w; exact congrArg (fun f : M ≃ₐ[K] M => f w) h
    exact isCyclic_of_injective emb hinj
  let F1 : IntermediateField EM M := IntermediateField.adjoin EM {yM}
  let F2 : IntermediateField EM M := IntermediateField.adjoin EM {zM}
  have hH_eq : F1.fixingSubgroup = F2.fixingSubgroup :=
    cyclic_unique_index_two F1.fixingSubgroup F2.fixingSubgroup
      (by rw [fixingSubgroup_index_eq_finrank F1, hdeg1])
      (by rw [fixingSubgroup_index_eq_finrank F2, hdeg2])
  have hF_eq : F1 = F2 :=
    (IsGalois.intermediateFieldEquivSubgroup (F := EM) (E := M)).injective hH_eq
  change yM ∈ F2
  rw [← hF_eq]
  exact IntermediateField.subset_adjoin EM {yM} (Set.mem_singleton yM)

private lemma finrank_adjoin_sqrt {F E : Type u} [Field F] [Field E] [Algebra F E]
    (a : F) (z : E) (hsq : z ^ 2 = algebraMap F E a) (hnot : ∀ r : F, r ^ 2 ≠ a) :
    Module.finrank F (IntermediateField.adjoin F ({z} : Set E)) = 2 := by
  have hint : IsIntegral F z :=
    IsIntegral.of_pow (by norm_num : 0 < 2) (by rw [hsq]; exact isIntegral_algebraMap)
  have hroot : Polynomial.aeval z (Polynomial.X ^ 2 - Polynomial.C a) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hsq, sub_self]
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C a) := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
    · rw [Polynomial.natDegree_X_pow_sub_C]; decide
    · intro r hr
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr
      exact hnot r hr
  have hmin : minpoly F z = Polynomial.X ^ 2 - Polynomial.C a :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot
      (Polynomial.monic_X_pow_sub_C _ two_ne_zero)).symm
  rw [IntermediateField.adjoin.finrank hint, hmin, Polynomial.natDegree_X_pow_sub_C]

private lemma exists_lin_comb_of_sqrt_in_cyclic_galois {K M : Type u} [Field K] [Field M]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M] [IsCyclic (M ≃ₐ[K] M)]
    (EM : IntermediateField K M) (a b : EM) (yM zM : M)
    (hy_sq : yM ^ 2 = algebraMap EM M a) (hy_not : ∀ r : EM, r ^ 2 ≠ a)
    (hz_sq : zM ^ 2 = algebraMap EM M b) (hz_not : ∀ r : EM, r ^ 2 ≠ b) :
    ∃ a0 b0 : EM, yM = algebraMap EM M a0 + algebraMap EM M b0 * zM := by
  have hdeg1 := finrank_adjoin_sqrt a yM hy_sq hy_not
  have hdeg2 := finrank_adjoin_sqrt b zM hz_sq hz_not
  have hy_in_F2 : yM ∈ IntermediateField.adjoin EM ({zM} : Set M) :=
    mem_adjoin_of_degree_two_in_cyclic_galois EM yM zM hdeg1 hdeg2
  have hz_int : IsIntegral EM zM :=
    IsIntegral.of_pow (by norm_num : 0 < 2) (by rw [hz_sq]; exact isIntegral_algebraMap)
  let hpb := IntermediateField.adjoin.powerBasis hz_int
  have hdim_pb : hpb.dim = 2 := by rw [← hpb.finrank]; exact hdeg2
  let yF2 : IntermediateField.adjoin EM ({zM} : Set M) := ⟨yM, hy_in_F2⟩
  let c := hpb.basis.repr yF2
  refine ⟨c ⟨0, by omega⟩, c ⟨1, by omega⟩, ?_⟩
  have hsum := hpb.basis.sum_repr yF2
  have hval : (∑ i : Fin hpb.dim, c i • (hpb.basis i : M)) = yM := by
    have := congrArg (fun w : IntermediateField.adjoin EM ({zM} : Set M) => (w : M)) hsum
    simpa [yF2] using this
  have hsum2 : (∑ i : Fin hpb.dim, c i • (hpb.basis i : M)) =
      c ⟨0, by omega⟩ • (hpb.basis ⟨0, by omega⟩ : M) +
      c ⟨1, by omega⟩ • (hpb.basis ⟨1, by omega⟩ : M) := by
    have : (Finset.univ : Finset (Fin hpb.dim)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
        Fin.ext_iff]
      have := i.isLt; omega
    rw [this, Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  have hb0 : (hpb.basis ⟨0, by omega⟩ : M) = 1 := by simp [hpb.basis_eq_pow]
  have hb1 : (hpb.basis ⟨1, by omega⟩ : M) = zM := by
    rw [hpb.basis_eq_pow, pow_one]
    exact congrArg Subtype.val (IntermediateField.adjoin.powerBasis_gen hz_int)
  rw [← hval, hsum2, hb0, hb1]
  simp [Algebra.smul_def]

private def subIntermediateField {K : Subfield Ω.{u}} {E M : IntermediateField K Ω.{u}}
    (_hEM : E ≤ M) : IntermediateField K M where
  carrier := {w : M | (w : Ω.{u}) ∈ E}
  mul_mem' := fun ha hb => E.mul_mem ha hb
  one_mem' := E.one_mem
  add_mem' := fun ha hb => E.add_mem ha hb
  zero_mem' := E.zero_mem
  inv_mem' := fun _ ha => E.inv_mem ha
  algebraMap_mem' := fun r => E.algebraMap_mem r

private lemma root_mod_torsion_two {K : Subfield Ω.{u}}
    (h2 : ζ.{u} 2 ∈ K) (h3 : ζ.{u} 3 ∉ K)
    (hmax : ∀ E : Subfield Ω.{u}, K ≤ E → ζ.{u} 3 ∉ E → E = K)
    (E : IntermediateField K Ω.{u}) [FiniteDimensional K E]
    (x : Eˣ) :
    ∃ y : Eˣ, ∃ t ∈ CommGroup.torsion Eˣ, y ^ 2 = t * x := by
    obtain ⟨yΩ, hyΩ⟩ := IsAlgClosed.exists_pow_nat_eq ((x : E) : Ω.{u}) (by norm_num : 0 < 2)
    by_cases hyE : yΩ ∈ E
    · have hy_ne : (⟨yΩ, hyE⟩ : E) ≠ 0 := by
        intro h0
        have : yΩ = 0 := congrArg Subtype.val h0
        rw [this, zero_pow two_ne_zero] at hyΩ
        exact Units.ne_zero x (Subtype.ext hyΩ.symm)
      refine ⟨Units.mk0 ⟨yΩ, hyE⟩ hy_ne, 1, Subgroup.one_mem _, ?_⟩
      ext
      simpa using hyΩ
    · obtain ⟨k, hk2, hζk, hζk1⟩ := exists_max_ζ_in_E h2 h3 hmax E
      let L1E : IntermediateField E Ω.{u} :=
        IntermediateField.adjoin E ({yΩ, ζ.{u} (k + 1)} : Set Ω.{u})
      let L1 : IntermediateField K Ω.{u} := L1E.restrictScalars K
      have : FiniteDimensional E L1E :=
        IntermediateField.finiteDimensional_adjoin (fun w hw => by
          rcases hw with rfl | rfl
          · exact IsIntegral.of_pow (by norm_num : 0 < 2) (by
              rw [hyΩ]; exact isIntegral_algebraMap (x := (x : E)))
          · exact IsIntegral.of_pow (by norm_num : 0 < 2) (by
              rw [ζ_sq k (by omega)]; exact isIntegral_algebraMap (x := (⟨ζ.{u} k, hζk⟩ : E))))
      let _ : Algebra K L1E := RingHom.toAlgebra ((algebraMap E L1E).comp (algebraMap K E))
      have : IsScalarTower K E L1E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      have : FiniteDimensional K L1E := Module.Finite.trans E L1E
      let eL1 : L1E ≃ₗ[K] L1 :=
        { toFun := fun w => ⟨w.1, w.2⟩
          invFun := fun w => ⟨w.1, w.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have : FiniteDimensional K L1 := Module.Finite.equiv eL1
      have : Normal K Ω.{u} := normal_K_Ω K
      let M : IntermediateField K Ω.{u} := IntermediateField.normalClosure K L1 Ω.{u}
      have : FiniteDimensional K M := normalClosure.is_finiteDimensional K L1 Ω.{u}
      have : Normal K M := normalClosure.normal K L1 Ω.{u}
      have : CharZero K := charZero_subfield K
      have : IsGalois K M := IsGalois.mk
      have hL1_le_M : L1 ≤ M := IntermediateField.le_normalClosure L1
      have hE_le_M : E ≤ M := fun w hw => hL1_le_M (L1E.algebraMap_mem ⟨w, hw⟩)
      have hyM : yΩ ∈ M := hL1_le_M (IntermediateField.subset_adjoin E _ (by simp))
      have hζM : ζ.{u} (k + 1) ∈ M := hL1_le_M (IntermediateField.subset_adjoin E _ (by simp))
      obtain ⟨hcycM, _⟩ := galois_over_K_cyclic_pow_two h2 h3 hmax M
      -- E as an intermediate field of M/K
      let EM : IntermediateField K M := subIntermediateField hE_le_M
      let aEM : EM := ⟨⟨(x : E).1, hE_le_M (x : E).2⟩, (x : E).2⟩
      let bEM : EM := ⟨⟨ζ.{u} k, hE_le_M hζk⟩, hζk⟩
      let yM : M := ⟨yΩ, hyM⟩
      let zM : M := ⟨ζ.{u} (k + 1), hζM⟩
      have hy_sq : yM ^ 2 = algebraMap EM M aEM := Subtype.ext hyΩ
      have hz_sq : zM ^ 2 = algebraMap EM M bEM := Subtype.ext (ζ_sq k (by omega))
      have hy_not : ∀ r : EM, r ^ 2 ≠ aEM := by
        intro r hr
        have hr' : ((r : M) : Ω.{u}) ^ 2 = yΩ ^ 2 := by
          have := congrArg (fun w : EM => (w.1 : Ω.{u})) hr
          simpa [aEM, hyΩ] using this
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr' with h | h
        · exact hyE (h ▸ r.2)
        · exact hyE ((show yΩ = -((r : M) : Ω.{u}) by rw [h, neg_neg]) ▸ E.neg_mem r.2)
      have hz_not : ∀ r : EM, r ^ 2 ≠ bEM := by
        intro r hr
        have hr' : ((r : M) : Ω.{u}) ^ 2 = ζ.{u} (k + 1) ^ 2 := by
          have := congrArg (fun w : EM => (w.1 : Ω.{u})) hr
          simpa [bEM, ζ_sq k (by omega)] using this
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr' with h | h
        · exact hζk1 (h ▸ r.2)
        · exact hζk1 ((show ζ.{u} (k + 1) = -((r : M) : Ω.{u}) by rw [h, neg_neg]) ▸ E.neg_mem r.2)
      obtain ⟨a0, b0, hy_lin⟩ :=
        exists_lin_comb_of_sqrt_in_cyclic_galois EM aEM bEM yM zM hy_sq hy_not hz_sq hz_not
      -- Square `yM = a0 + b0 * zM`: `x = (a0^2 + b0^2 * ζ k) + (2 * a0 * b0) * ζ (k+1)`
      have ha_eq : ((a0 : M) : Ω.{u}) = 0 := by
        by_contra ha_ne
        have hb_ne : ((b0 : M) : Ω.{u}) ≠ 0 := by
          intro hb0
          have hy_eq : yΩ = ((a0 : M) : Ω.{u}) := by
            have := congrArg Subtype.val hy_lin
            simpa [yM, zM, hb0] using this
          exact hyE (hy_eq ▸ a0.2)
        have h2ab_ne : 2 * ((a0 : M) : Ω.{u}) * ((b0 : M) : Ω.{u}) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) ha_ne) hb_ne
        have hsq_lin : (x : E).1 =
            ((a0 : M) : Ω.{u}) ^ 2 + ((b0 : M) : Ω.{u}) ^ 2 * ζ.{u} k +
              2 * ((a0 : M) : Ω.{u}) * ((b0 : M) : Ω.{u}) * ζ.{u} (k + 1) := by
          have hy_val : yΩ = ((a0 : M) : Ω.{u}) + ((b0 : M) : Ω.{u}) * ζ.{u} (k + 1) :=
            congrArg Subtype.val hy_lin
          calc (x : E).1 = yΩ ^ 2 := hyΩ.symm
            _ = (((a0 : M) : Ω.{u}) + ((b0 : M) : Ω.{u}) * ζ.{u} (k + 1)) ^ 2 := by rw [hy_val]
            _ = ((a0 : M) : Ω.{u}) ^ 2 + ((b0 : M) : Ω.{u}) ^ 2 * (ζ.{u} (k + 1) ^ 2) +
                  2 * ((a0 : M) : Ω.{u}) * ((b0 : M) : Ω.{u}) * ζ.{u} (k + 1) := by ring
            _ = _ := by rw [ζ_sq k (by omega)]
        have hζ_eq : ζ.{u} (k + 1) =
            ((x : E).1 - (((a0 : M) : Ω.{u}) ^ 2 + ((b0 : M) : Ω.{u}) ^ 2 * ζ.{u} k)) /
              (2 * ((a0 : M) : Ω.{u}) * ((b0 : M) : Ω.{u})) := by
          rw [eq_div_iff h2ab_ne]; linear_combination -hsq_lin
        apply hζk1
        rw [hζ_eq]
        have htwoE : (2 : Ω.{u}) ∈ E := by
          rw [show (2 : Ω.{u}) = 1 + 1 by norm_num]; exact E.add_mem E.one_mem E.one_mem
        exact E.div_mem (E.sub_mem (x : E).2
          (E.add_mem (pow_mem a0.2 2) (E.mul_mem (pow_mem b0.2 2) hζk)))
          (E.mul_mem (E.mul_mem htwoE a0.2) b0.2)
      -- So `yΩ = b0 * ζ (k + 1)`, hence `b0 ^ 2 = (ζ k)⁻¹ * x`!
      have hy_val : yΩ = ((b0 : M) : Ω.{u}) * ζ.{u} (k + 1) := by
        have := congrArg Subtype.val hy_lin
        simpa [yM, zM, ha_eq] using this
      have hb_sq : ((b0 : M) : Ω.{u}) ^ 2 * ζ.{u} k = (x : E).1 := by
        calc ((b0 : M) : Ω.{u}) ^ 2 * ζ.{u} k
            = ((b0 : M) : Ω.{u}) ^ 2 * ζ.{u} (k + 1) ^ 2 := by rw [ζ_sq k (by omega)]
          _ = (((b0 : M) : Ω.{u}) * ζ.{u} (k + 1)) ^ 2 := by ring
          _ = yΩ ^ 2 := by rw [← hy_val]
          _ = (x : E).1 := hyΩ
      let bE : E := ⟨((b0 : M) : Ω.{u}), b0.2⟩
      have hbE_ne : bE ≠ 0 := by
        intro h0
        have : ((b0 : M) : Ω.{u}) = 0 := congrArg Subtype.val h0
        rw [this, zero_pow two_ne_zero, zero_mul] at hb_sq
        exact Units.ne_zero x (Subtype.ext hb_sq.symm)
      let ζkE : E := ⟨ζ.{u} k, hζk⟩
      have hζkE_ne : ζkE ≠ 0 := fun h0 => ζ_ne_zero.{u} k (congrArg Subtype.val h0)
      let t : Eˣ := (Units.mk0 ζkE hζkE_ne)⁻¹
      have ht_tor : t ∈ CommGroup.torsion Eˣ := by
        rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
        refine ⟨2 ^ k, pow_pos (by norm_num) k, ?_⟩
        ext
        simp only [t, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0,
          Units.val_one, inv_pow]
        have : ζkE ^ (2 ^ k) = 1 := Subtype.ext (ζ_pow_two_pow.{u} k)
        rw [this, inv_one]
      refine ⟨Units.mk0 bE hbE_ne, t, ht_tor, ?_⟩
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_mk0, t,
        Units.val_inv_eq_inv_val]
      change ((b0 : M) : Ω.{u}) ^ 2 = (ζ.{u} k)⁻¹ * (x : E).1
      rw [← hb_sq, mul_comm (((b0 : M) : Ω.{u}) ^ 2), inv_mul_cancel_left₀ (ζ_ne_zero.{u} k)]

private lemma finrank_dvd_of_le {F L : Type u} [Field F] [Field L] [Algebra F L]
    {A B : IntermediateField F L} (hAB : A ≤ B) :
    Module.finrank F A ∣ Module.finrank F B := by
  let _ : Algebra A B := (IntermediateField.inclusion hAB).toAlgebra
  have : IsScalarTower F A B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ⟨Module.finrank A B, (Module.finrank_mul_finrank F A B).symm⟩

private lemma root_mod_torsion_odd_prime {K : Subfield Ω.{u}}
    (h2 : ζ.{u} 2 ∈ K) (h3 : ζ.{u} 3 ∉ K)
    (hmax : ∀ E : Subfield Ω.{u}, K ≤ E → ζ.{u} 3 ∉ E → E = K)
    (E : IntermediateField K Ω.{u}) [FiniteDimensional K E]
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (x : Eˣ) :
    ∃ y : Eˣ, ∃ t ∈ CommGroup.torsion Eˣ, y ^ p = t * x := by
    obtain ⟨yΩ, hyΩ⟩ := IsAlgClosed.exists_pow_nat_eq ((x : E) : Ω.{u}) hp.pos
    let f : Polynomial E := minpoly E yΩ
    have hy_int : IsIntegral E yΩ :=
      IsIntegral.of_pow hp.pos (by rw [hyΩ]; exact isIntegral_algebraMap (x := (x : E)))
    have hf_monic : f.Monic := minpoly.monic hy_int
    let d : ℕ := f.natDegree
    -- Show `d` divides `2 ^ m` for some `m`
    let L1E : IntermediateField E Ω.{u} := IntermediateField.adjoin E ({yΩ} : Set Ω.{u})
    let L1 : IntermediateField K Ω.{u} := L1E.restrictScalars K
    have : FiniteDimensional E L1E :=
      IntermediateField.finiteDimensional_adjoin (fun w hw => by
        simp only [Set.mem_singleton_iff] at hw; exact hw ▸ hy_int)
    let _ : Algebra K L1E := RingHom.toAlgebra ((algebraMap E L1E).comp (algebraMap K E))
    have : IsScalarTower K E L1E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : FiniteDimensional K L1E := Module.Finite.trans E L1E
    let eL1 : L1E ≃ₗ[K] L1 :=
      { toFun := fun w => ⟨w.1, w.2⟩
        invFun := fun w => ⟨w.1, w.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have : FiniteDimensional K L1 := Module.Finite.equiv eL1
    have : Normal K Ω.{u} := normal_K_Ω K
    let M : IntermediateField K Ω.{u} := IntermediateField.normalClosure K L1 Ω.{u}
    have : FiniteDimensional K M := normalClosure.is_finiteDimensional K L1 Ω.{u}
    have : Normal K M := normalClosure.normal K L1 Ω.{u}
    have : CharZero K := charZero_subfield K
    have : IsGalois K M := IsGalois.mk
    obtain ⟨_, m, hm⟩ := galois_over_K_cyclic_pow_two h2 h3 hmax M
    have hd_dvd_pow2 : d ∣ 2 ^ m := by
      have hd_eq : d = Module.finrank E L1E :=
        (IntermediateField.adjoin.finrank hy_int).symm
      have h1 : Module.finrank E L1E ∣ Module.finrank K L1 := by
        refine ⟨Module.finrank K E, ?_⟩
        rw [mul_comm, ← eL1.finrank_eq]
        exact (Module.finrank_mul_finrank K E L1E).symm
      have h2 : Module.finrank K L1 ∣ Module.finrank K M :=
        finrank_dvd_of_le (IntermediateField.le_normalClosure L1)
      rw [hd_eq, ← hm]
      exact dvd_trans h1 h2
    have hcop : Nat.Coprime d p := by
      have hcop2 : Nat.Coprime (2 ^ m) p :=
        (((Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h =>
          hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).symm).pow_left m
      exact Nat.Coprime.coprime_dvd_left hd_dvd_pow2 hcop2
    -- Every root of `f` in `Ω` has `r ^ p = x`
    have hf_dvd : f ∣ Polynomial.X ^ p - Polynomial.C (x : E) := by
      refine minpoly.dvd E yΩ ?_
      simp [hyΩ]
    have hroots_pow : ∀ r ∈ (f.map (algebraMap E Ω.{u})).roots, r ^ p = ((x : E) : Ω.{u}) := by
      intro r hr
      have hr0 : Polynomial.eval r (f.map (algebraMap E Ω.{u})) = 0 :=
        (Polynomial.mem_roots (Polynomial.map_monic_ne_zero hf_monic)).mp hr
      have hdvd_map : f.map (algebraMap E Ω.{u}) ∣
          (Polynomial.X ^ p - Polynomial.C (x : E)).map (algebraMap E Ω.{u}) :=
        Polynomial.map_dvd (algebraMap E Ω.{u}) hf_dvd
      obtain ⟨q, hq⟩ := hdvd_map
      have hev := congrArg (Polynomial.eval r) hq
      simp only [Polynomial.eval_mul, hr0, zero_mul, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at hev
      exact sub_eq_zero.mp hev
    -- Evaluate `f.map (algebraMap E Ω)` at 0 using `Splits`
    have hsplits : (f.map (algebraMap E Ω.{u})).Splits := IsAlgClosed.splits _
    have hprod_eq := hsplits.eq_prod_roots_of_monic (hf_monic.map (algebraMap E Ω.{u}))
    have hcard_roots : (f.map (algebraMap E Ω.{u})).roots.card = d := by
      rw [← hsplits.natDegree_eq_card_roots, Polynomial.natDegree_map]
    have h0_eq : algebraMap E Ω.{u} (f.coeff 0) =
        (-1 : Ω.{u}) ^ d * (f.map (algebraMap E Ω.{u})).roots.prod := by
      have hev := congrArg (Polynomial.eval 0) hprod_eq
      simp only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub] at hev
      rw [← Polynomial.coeff_map (algebraMap E Ω.{u}) 0,
        Polynomial.coeff_zero_eq_eval_zero, hev]
      have hneg : (Multiset.map (fun a : Ω.{u} => -a) (f.map (algebraMap E Ω.{u})).roots).prod =
          (-1 : Ω.{u}) ^ (f.map (algebraMap E Ω.{u})).roots.card *
            (f.map (algebraMap E Ω.{u})).roots.prod := by
        rw [show (fun a : Ω.{u} => -a) = (fun a : Ω.{u} => (-1 : Ω.{u}) * a) by ext a; ring]
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id']
      rw [hneg, hcard_roots]
    let c : E := (-1 : E) ^ d * f.coeff 0
    have hc_pow : c ^ p = (x : E) ^ d := by
      apply (algebraMap E Ω.{u}).injective
      simp only [c, map_pow, map_mul, map_neg, map_one, h0_eq]
      rw [← mul_assoc, ← mul_pow, show (-1 : Ω.{u}) * (-1) = 1 by ring, one_pow, one_mul]
      have hpow_prod : ∀ s : Multiset Ω.{u}, s.prod ^ p = (s.map (· ^ p)).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih => simp [mul_pow, ih]
      rw [hpow_prod]
      have hmap : Multiset.map (fun r : Ω.{u} => r ^ p) (f.map (algebraMap E Ω.{u})).roots =
          Multiset.replicate d ((x : E) : Ω.{u}) :=
        Multiset.eq_replicate.mpr ⟨by simp [hcard_roots], fun y hy => by
          rcases Multiset.mem_map.mp hy with ⟨r, hr, rfl⟩
          exact hroots_pow r hr⟩
      rw [hmap, Multiset.prod_replicate]
      rfl
    have hc_ne : c ≠ 0 := by
      intro h0
      rw [h0, zero_pow hp.ne_zero] at hc_pow
      exact pow_ne_zero d (Units.ne_zero x) hc_pow.symm
    let cU : Eˣ := Units.mk0 c hc_ne
    have hcU_pow : cU ^ p = x ^ d :=
      Units.ext (by simpa [cU] using hc_pow)
    -- Bézout's identity: `d * u + p * v = 1`
    let u : ℤ := Nat.gcdA d p
    let v : ℤ := Nat.gcdB d p
    have hbez : (d : ℤ) * u + (p : ℤ) * v = 1 := by
      have := Nat.gcd_eq_gcd_ab d p
      rw [hcop.gcd_eq_one, Nat.cast_one] at this
      exact this.symm
    refine ⟨cU ^ u * x ^ v, 1, Subgroup.one_mem _, ?_⟩
    rw [one_mul, mul_pow, ← zpow_natCast (cU ^ u) p, ← zpow_natCast (x ^ v) p,
      ← zpow_mul, ← zpow_mul, mul_comm u (p : ℤ), zpow_mul, zpow_natCast, hcU_pow,
      ← zpow_natCast x d, ← zpow_mul, ← zpow_add, mul_comm v (p : ℤ), hbez, zpow_one]

private lemma divisible_mod_torsion_of_K {K : Subfield Ω.{u}}
    (h2 : ζ.{u} 2 ∈ K) (h3 : ζ.{u} 3 ∉ K)
    (hmax : ∀ E : Subfield Ω.{u}, K ≤ E → ζ.{u} 3 ∉ E → E = K) :
    DivisibleModuloTorsion K := by
  intro L hFL hAlgKL hFinKL
  let _ := hFL
  let _ := hAlgKL
  let _ := hFinKL
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let φ : L →ₐ[K] Ω.{u} := IsAlgClosed.lift
  let E : IntermediateField K Ω.{u} := φ.fieldRange
  let e : L ≃ₐ[K] E := AlgEquiv.ofInjectiveField φ
  have : FiniteDimensional K E := Module.Finite.equiv e.toLinearEquiv
  -- Transport `RootableBy` along `e : L ≃ₐ[K] E`
  have hE_root : ∀ {n : ℕ}, n ≠ 0 →
      Function.Surjective (fun a : Eˣ ⧸ CommGroup.torsion Eˣ => a ^ n) := by
    intro n hn q
    induction q using QuotientGroup.induction_on with
    | H x =>
      -- Strong induction on `n ≥ 1`
      suffices ∀ m : ℕ, 0 < m → ∀ z : Eˣ,
          ∃ y : Eˣ, ∃ t ∈ CommGroup.torsion Eˣ, y ^ m = t * z by
        obtain ⟨y, t, ht, hyt⟩ := this n (Nat.pos_of_ne_zero hn) x
        refine ⟨QuotientGroup.mk y, ?_⟩
        dsimp only
        rw [← QuotientGroup.mk_pow, hyt, QuotientGroup.mk_mul,
          (QuotientGroup.eq_one_iff t).mpr ht, one_mul]
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro hm z
        by_cases hm1 : m = 1
        · subst hm1; exact ⟨z, 1, Subgroup.one_mem _, by simp⟩
        · let p := m.minFac
          have hp : p.Prime := Nat.minFac_prime hm1
          have hpdvd : p ∣ m := Nat.minFac_dvd m
          obtain ⟨r, hr⟩ := hpdvd
          have hr_pos : 0 < r := by
            by_contra h0; push Not at h0
            have : r = 0 := by omega
            rw [this, mul_zero] at hr; omega
          have hr_lt : r < m := by
            rw [hr]; exact lt_mul_of_one_lt_left hr_pos hp.one_lt
          obtain ⟨y1, t1, ht1, hy1⟩ :=
            if hp2 : p = 2 then hp2 ▸ root_mod_torsion_two h2 h3 hmax E z
            else root_mod_torsion_odd_prime h2 h3 hmax E p hp hp2 z
          obtain ⟨y2, t2, ht2, hy2⟩ := ih r hr_lt hr_pos y1
          refine ⟨y2, t2 ^ p * t1,
            Subgroup.mul_mem _ (Subgroup.pow_mem _ ht2 p) ht1, ?_⟩
          rw [hr, mul_comm, pow_mul, hy2, mul_pow, hy1, mul_assoc]
  -- Transfer surjectivity from `E` to `L` via `e.toRingEquiv`
  let eU : Lˣ ≃* Eˣ := Units.mapEquiv e.toRingEquiv.toMulEquiv
  refine ⟨@rootableByOfPowLeftSurj (Lˣ ⧸ CommGroup.torsion Lˣ) ℕ _ _ _ (fun {n} hn q => ?_)⟩
  induction q using QuotientGroup.induction_on with
  | H x =>
    obtain ⟨qE, hqE⟩ := hE_root hn (QuotientGroup.mk (eU x))
    induction qE using QuotientGroup.induction_on with
    | H yE =>
      refine ⟨QuotientGroup.mk (eU.symm yE), ?_⟩
      dsimp only at hqE ⊢
      rw [← QuotientGroup.mk_pow]
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq] at hqE
      rw [QuotientGroup.eq]
      have htor : eU ((eU.symm yE ^ n)⁻¹ * x) ∈ CommGroup.torsion Eˣ := by
        simpa [map_mul, map_inv, map_pow] using hqE
      rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one] at htor ⊢
      obtain ⟨k, hkpos, hk⟩ := htor
      refine ⟨k, hkpos, ?_⟩
      apply eU.injective
      rw [map_pow, map_one, hk]

private lemma disproof_main : ¬ (type_of% @OMA.S_mo_511709.main.{u}) := by
  intro hmain
  obtain ⟨K, h2, h3, hmax⟩ := exists_max_subfield.{u}
  have hK := (hmain K).2
  have hdiv : DivisibleModuloTorsion K := divisible_mod_torsion_of_K h2 h3 hmax
  exact not_listedClass h2 h3 (hK.mp hdiv)

end OMA511709Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511709.main) :=
  OMA511709Disproof.disproof_main

