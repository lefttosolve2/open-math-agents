import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H2_R1_H1_R1

-- Step Erdos90.erdos_90.variants.sawin_explicit.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos90.erdos_90.variants.sawin_explicit.R1.H2.R1.H1.R1
-- Credit: @edwardlee23

/-!
The field M is generated over Q by the square roots of 3, 5, 7, ..., 43, built as a chain of
quadratic steps K(t) with t a root of X^2 - a X - c, a integral in K, and t-derivative value 2t - a
equal to a square root of q. The relative different contains 2t - a, so each step multiplies the
squared discriminant bound by q, and the chain gives disc(M)^2 dividing (4 * 3 * 5 * ... * 43)^[M:Q].
Odd primes up to 29: every e is at least 2 (p is a square) and the sum of f(e-1) is at most half the
degree (different exponent bound), so e = 2. The prime 2: a chain of odd discriminant gives a subfield
M1 unramified at 2 with [M:M1] at most 2. Other primes do not divide the discriminant.
-/
open NumberField Polynomial IntermediateField

namespace OMA.SawinDisc

theorem step {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (θ : 𝓞 L) (htop : Algebra.adjoin K {algebraMap (𝓞 L) L θ} = ⊤)
    (g : Polynomial (𝓞 K)) (hg : g.Monic) (hgθ : aeval θ g = 0) :
    (discr L).natAbs ∣ (Algebra.norm ℤ (aeval θ (derivative g))).natAbs * (discr K).natAbs ^ Module.finrank K L := by
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)]
  apply mul_dvd_mul_right
  have hint : IsIntegral (𝓞 K) θ := ⟨g, hg, hgθ⟩
  have hdvd : minpoly (𝓞 K) θ ∣ g := minpoly.isIntegrallyClosed_dvd hint hgθ
  obtain ⟨h, hh⟩ := hdvd
  have hd : aeval θ (derivative (minpoly (𝓞 K) θ)) ∣ aeval θ (derivative g) := by
    rw [hh, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact dvd_mul_right _ _
  have hmem : aeval θ (derivative g) ∈ differentIdeal (𝓞 K) (𝓞 L) :=
    Ideal.mem_of_dvd _ hd (aeval_derivative_mem_differentIdeal (𝓞 K) K L θ htop)
  have hle : Ideal.span {aeval θ (derivative g)} ≤ differentIdeal (𝓞 K) (𝓞 L) :=
    (Ideal.span_singleton_le_iff_mem _).mpr hmem
  have := Ideal.absNorm_dvd_absNorm_of_le hle
  rwa [Ideal.absNorm_span_singleton] at this


def Bound (E : IntermediateField ℚ ℝ) [NumberField E] (X : ℕ) : Prop :=
  (NumberField.discr E).natAbs ^ 2 ∣ X ^ Module.finrank ℚ E

theorem int_of_root (θ a : ℝ) (c : ℤ) (hai : IsIntegral ℤ a) (h1 : θ^2 - a*θ - c = 0) :
    IsIntegral ℤ θ := by
  let R := integralClosure ℤ ℝ
  let aR : R := ⟨a, hai⟩
  have hm : (X ^ 2 - (C aR * X + C (c : R)) : R[X]).Monic :=
    monic_X_pow_sub (degree_linear_le.trans_lt (by norm_num))
  have hr : IsIntegral R θ := ⟨_, hm, by
    rw [← aeval_def]; simp [aR]; linear_combination h1⟩
  exact isIntegral_trans (R := ℤ) (A := R) θ hr

theorem stepR (K : IntermediateField ℚ ℝ) [NumberField K] (θ a δ : ℝ) (c : ℤ) (q Y : ℕ)
    (haK : a ∈ K) (hai : IsIntegral ℤ a) (h1 : θ^2 - a*θ - c = 0) (h2 : 2*θ - a = δ) (h3 : δ^2 = q)
    (hX : Bound K Y) :
    haveI : FiniteDimensional ℚ ℚ⟮θ⟯ := IntermediateField.adjoin.finiteDimensional
      ((int_of_root θ a c hai h1).tower_top)
    haveI : NumberField ↥(K ⊔ ℚ⟮θ⟯) := {}
    Bound (K ⊔ ℚ⟮θ⟯) (q * Y) := by
  have hθi := int_of_root θ a c hai h1
  haveI : FiniteDimensional ℚ ℚ⟮θ⟯ := IntermediateField.adjoin.finiteDimensional hθi.tower_top
  haveI : NumberField ↥(K ⊔ ℚ⟮θ⟯) := {}
  set L := K ⊔ ℚ⟮θ⟯ with hLdef
  have hKL : K ≤ L := le_sup_left
  have hθL : θ ∈ L := (le_sup_right : ℚ⟮θ⟯ ≤ L) (IntermediateField.mem_adjoin_simple_self ℚ θ)
  have haL : a ∈ L := hKL haK
  have hδL : δ ∈ L := by rw [← h2]; exact sub_mem (by simpa [two_mul] using add_mem hθL hθL) haL
  letI : Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let emb : L →+* ℝ := L.val.toRingHom
  have emb_inj : Function.Injective emb := Subtype.val_injective
  have intL : ∀ (y : ℝ) (hy : y ∈ L), IsIntegral ℤ y → IsIntegral ℤ (⟨y, hy⟩ : L) := by
    intro y hy hint
    exact (isIntegral_algHom_iff emb.toIntAlgHom emb_inj).mp hint
  have intK : IsIntegral ℤ (⟨a, haK⟩ : K) :=
    (isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom Subtype.val_injective).mp hai
  let θL : 𝓞 L := ⟨⟨θ, hθL⟩, intL θ hθL hθi⟩
  let aK : 𝓞 K := ⟨⟨a, haK⟩, intK⟩
  have hδi : IsIntegral ℤ δ := by rw [show δ = θ + θ - a by linarith]; exact (hθi.add hθi).sub hai
  let δL : 𝓞 L := ⟨⟨δ, hδL⟩, intL δ hδL hδi⟩
  let g : (𝓞 K)[X] := X ^ 2 - C aK * X - C (c : 𝓞 K)
  have toR : ∀ x y : 𝓞 L, ((x : L) : ℝ) = ((y : L) : ℝ) → x = y := fun x y h =>
    RingOfIntegers.ext (Subtype.ext h)
  have hcoe : (((algebraMap (𝓞 K) (𝓞 L) aK : 𝓞 L) : L) : ℝ) = a := rfl
  have hgev : aeval θL g = θL ^ 2 - algebraMap (𝓞 K) (𝓞 L) aK * θL - (c : 𝓞 L) := by
    simp only [g, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_intCast]
  have hgθ : aeval θL g = 0 := by
    rw [hgev]
    apply toR
    have hθc : ((θL : L) : ℝ) = θ := rfl
    have hc : (((c : 𝓞 L) : L) : ℝ) = c := by simp
    push_cast
    rw [hcoe, hθc, hc]
    linear_combination h1
  have hm : g.Monic := by
    show (X ^ 2 - C aK * X - C (c : 𝓞 K)).Monic
    rw [sub_sub]; exact monic_X_pow_sub (degree_linear_le.trans_lt (by norm_num))
  have hder : aeval θL (derivative g) = δL := by
    apply toR
    have hθc : ((θL : L) : ℝ) = θ := rfl
    have hδc : ((δL : L) : ℝ) = δ := rfl
    simp [g]
    have e1 : ((algebraMap (𝓞 L) L θL : L) : ℝ) = θ := rfl
    have e2 : ((algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) aK) : L) : ℝ) = a := rfl
    rw [e1, e2, hδc]
    linarith
  have htop : Algebra.adjoin K {algebraMap (𝓞 L) L θL} = ⊤ := by
    have hθ' : (algebraMap (𝓞 L) L θL) = (⟨θ, hθL⟩ : L) := rfl
    haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    have hint' : IsIntegral K (⟨θ, hθL⟩ : L) := .of_finite K _
    rw [hθ', ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint'.isAlgebraic]
    have hE : IntermediateField.adjoin K {(⟨θ, hθL⟩ : L)} = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨y, hy⟩ -
      let E := IntermediateField.adjoin K {(⟨θ, hθL⟩ : L)}
      have hK : K ≤ ((E.restrictScalars ℚ).map L.val) := fun k hk => by
        simp only [← SetLike.mem_coe, IntermediateField.coe_map, Set.mem_image]; exact ⟨⟨k, hKL hk⟩, E.algebraMap_mem ⟨k, hk⟩, rfl⟩
      have hθE : θ ∈ ((E.restrictScalars ℚ).map L.val) := by
        simp only [← SetLike.mem_coe, IntermediateField.coe_map, Set.mem_image]
        exact ⟨⟨θ, hθL⟩, IntermediateField.mem_adjoin_simple_self K _, rfl⟩
      have hLE : L ≤ ((E.restrictScalars ℚ).map L.val) := sup_le hK (IntermediateField.adjoin_simple_le_iff.mpr hθE)
      have hyE := hLE hy
      simp only [← SetLike.mem_coe, IntermediateField.coe_map, Set.mem_image] at hyE
      obtain ⟨z, hz, hzy⟩ := hyE
      have hz' : z = ⟨y, hy⟩ := Subtype.ext hzy
      rw [← hz']
      exact hz
    rw [hE]
    rfl
  have hs := step θL htop g hm hgθ
  rw [hder] at hs
  have hN : (Algebra.norm ℤ δL).natAbs ^ 2 = q ^ Module.finrank ℚ L := by
    have h4 : δL ^ 2 = algebraMap ℤ (𝓞 L) (q : ℤ) := by
      apply toR; push_cast; exact h3
    have h5 : (Algebra.norm ℤ δL) ^ 2 = (q : ℤ) ^ Module.finrank ℚ L := by
      rw [← map_pow, h4, Algebra.norm_algebraMap, RingOfIntegers.rank]
    have h6 := congrArg Int.natAbs h5
    rw [Int.natAbs_pow, Int.natAbs_pow] at h6
    simpa using h6
  have hn : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ K L
  unfold Bound at hX ⊢
  have h7 := pow_dvd_pow_of_dvd hs 2
  rw [mul_pow, hN, ← pow_mul] at h7
  refine h7.trans ?_
  rw [mul_pow]
  apply mul_dvd_mul_left
  rw [← hn]
  convert pow_dvd_pow_of_dvd hX (Module.finrank K L) using 1 <;> ring


noncomputable def F : List ℝ → IntermediateField ℚ ℝ
  | [] => ⊥
  | θ :: l => F l ⊔ ℚ⟮θ⟯

def Good : List (ℝ × ℝ × ℤ × ℝ × ℕ) → Prop
  | [] => True
  | (θ, a, c, δ, q) :: l => Good l ∧ a ∈ F (l.map Prod.fst) ∧ IsIntegral ℤ a ∧
      θ ^ 2 - a * θ - c = 0 ∧ 2 * θ - a = δ ∧ δ ^ 2 = q

theorem bound_bot : ∃ h : NumberField (⊥ : IntermediateField ℚ ℝ), @Bound ⊥ h 1 := by
  haveI : NumberField (⊥ : IntermediateField ℚ ℝ) := {}
  refine ⟨this, ?_⟩
  unfold Bound
  rw [NumberField.discr_eq_discr_of_algEquiv _ (IntermediateField.botEquiv ℚ ℝ), NumberField.discr_rat]
  simp

theorem chain : ∀ L : List (ℝ × ℝ × ℤ × ℝ × ℕ), Good L →
    ∃ h : NumberField (F (L.map Prod.fst)), @Bound _ h (L.map (fun x => x.2.2.2.2)).prod
  | [], _ => bound_bot
  | (θ, a, c, δ, q) :: l, ⟨hl, haK, hai, h1, h2, h3⟩ => by
    obtain ⟨inst, hb⟩ := chain l hl
    have hθi := int_of_root θ a c hai h1
    haveI : FiniteDimensional ℚ ℚ⟮θ⟯ := IntermediateField.adjoin.finiteDimensional hθi.tower_top
    haveI : NumberField ↥(F (l.map Prod.fst) ⊔ ℚ⟮θ⟯) := {}
    refine ⟨this, ?_⟩
    have := stepR (F (l.map Prod.fst)) θ a δ c q _ haK hai h1 h2 h3 hb
    simpa [F] using this


theorem F_mono (θ : ℝ) (l : List ℝ) : F l ≤ F (θ :: l) := le_sup_left

theorem mem_F_head (θ : ℝ) (l : List ℝ) : θ ∈ F (θ :: l) :=
  (le_sup_right : ℚ⟮θ⟯ ≤ F l ⊔ ℚ⟮θ⟯) (IntermediateField.mem_adjoin_simple_self ℚ θ)

theorem mem_F : ∀ (l : List ℝ) (θ : ℝ), θ ∈ l → θ ∈ F l
  | [], θ, h => absurd h (List.not_mem_nil)
  | x :: l, θ, h => by
    rcases List.mem_cons.mp h with h | h
    · rw [h]; exact mem_F_head x l
    · exact F_mono x l (mem_F l θ h)

theorem good_hub (l : List (ℝ × ℝ × ℤ × ℝ × ℕ)) (s t : ℝ) (m n : ℕ) (c : ℤ) (hl : Good l)
    (hs : s ∈ F (l.map Prod.fst)) (hsi : IsIntegral ℤ s) (hs2 : s ^ 2 = m) (ht2 : t ^ 2 = n)
    (hc : 4 * (c : ℝ) = n - m) : Good (((s + t) / 2, s, c, t, n) :: l) :=
  ⟨hl, hs, hsi, by linear_combination (-1/4 : ℝ) * hs2 + (1/4 : ℝ) * ht2 - (1/4 : ℝ) * hc, by ring, ht2⟩

theorem sqrt_sq' (n : ℕ) : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)

theorem sqrt_int (n : ℕ) : IsIntegral ℤ (Real.sqrt n) :=
  int_of_root _ 0 n isIntegral_zero (by rw [sqrt_sq']; push_cast; ring)

noncomputable def hub (s t : ℝ) (n : ℕ) (c : ℤ) : ℝ × ℝ × ℤ × ℝ × ℕ := ((s + t) / 2, s, c, t, n)

noncomputable def LM : List (ℝ × ℝ × ℤ × ℝ × ℕ) :=
  [hub 1 (Real.sqrt 41) 41 10, hub 1 (Real.sqrt 37) 37 9, hub 1 (Real.sqrt 29) 29 7,
   hub 1 (Real.sqrt 17) 17 4, hub 1 (Real.sqrt 13) 13 3, hub 1 (Real.sqrt 5) 5 1,
   hub (Real.sqrt 3) (Real.sqrt 43) 43 10, hub (Real.sqrt 3) (Real.sqrt 31) 31 7,
   hub (Real.sqrt 3) (Real.sqrt 23) 23 5, hub (Real.sqrt 3) (Real.sqrt 19) 19 4,
   hub (Real.sqrt 3) (Real.sqrt 11) 11 2, hub (Real.sqrt 3) (Real.sqrt 7) 7 1,
   (Real.sqrt 3, 0, 3, 2 * Real.sqrt 3, 12)]

theorem good_LM : Good LM := by
  have base : Good [(Real.sqrt 3, 0, 3, 2 * Real.sqrt 3, 12)] := by
    refine ⟨trivial, zero_mem _, isIntegral_zero, ?_, by ring, ?_⟩
    · have := sqrt_sq' 3; push_cast at this ⊢; linarith
    · have := sqrt_sq' 3; push_cast at this ⊢; nlinarith
  have m3 : ∀ l : List (ℝ × ℝ × ℤ × ℝ × ℕ),
      Real.sqrt 3 ∈ l.map Prod.fst → Real.sqrt 3 ∈ F (l.map Prod.fst) := fun l h => mem_F _ _ h
  unfold LM hub
  have s3 := sqrt_int 3
  have q3 := sqrt_sq' 3
  refine good_hub _ _ _ 1 _ _ ?_ (one_mem _) isIntegral_one (by norm_num) (sqrt_sq' 41) (by norm_num)
  refine good_hub _ _ _ 1 _ _ ?_ (one_mem _) isIntegral_one (by norm_num) (sqrt_sq' 37) (by norm_num)
  refine good_hub _ _ _ 1 _ _ ?_ (one_mem _) isIntegral_one (by norm_num) (sqrt_sq' 29) (by norm_num)
  refine good_hub _ _ _ 1 _ _ ?_ (one_mem _) isIntegral_one (by norm_num) (sqrt_sq' 17) (by norm_num)
  refine good_hub _ _ _ 1 _ _ ?_ (one_mem _) isIntegral_one (by norm_num) (sqrt_sq' 13) (by norm_num)
  refine good_hub _ _ _ 1 _ _ ?_ (one_mem _) isIntegral_one (by norm_num) (sqrt_sq' 5) (by norm_num)
  refine good_hub _ _ _ 3 _ _ ?_ (m3 _ (by simp)) s3 q3 (sqrt_sq' 43) (by norm_num)
  refine good_hub _ _ _ 3 _ _ ?_ (m3 _ (by simp)) s3 q3 (sqrt_sq' 31) (by norm_num)
  refine good_hub _ _ _ 3 _ _ ?_ (m3 _ (by simp)) s3 q3 (sqrt_sq' 23) (by norm_num)
  refine good_hub _ _ _ 3 _ _ ?_ (m3 _ (by simp)) s3 q3 (sqrt_sq' 19) (by norm_num)
  refine good_hub _ _ _ 3 _ _ ?_ (m3 _ (by simp)) s3 q3 (sqrt_sq' 11) (by norm_num)
  refine good_hub _ _ _ 3 _ _ base (m3 _ (by simp)) s3 q3 (sqrt_sq' 7) (by norm_num)

theorem LM_prod : (LM.map (fun x => x.2.2.2.2)).prod = 26165522663340060 := by
  simp [LM, hub]


theorem F_le (X : IntermediateField ℚ ℝ) : ∀ l : List ℝ, (∀ θ ∈ l, θ ∈ X) → F l ≤ X
  | [], _ => bot_le
  | θ :: l, h => sup_le (F_le X l (fun x hx => h x (List.mem_cons_of_mem _ hx)))
      (IntermediateField.adjoin_simple_le_iff.mpr (h θ List.mem_cons_self))

theorem top_of_map (E : IntermediateField ℚ ℝ) (S : IntermediateField ℚ E) (h : E ≤ S.map E.val) :
    S = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨y, hy⟩ -
  have hyS := h hy
  simp only [← SetLike.mem_coe, IntermediateField.coe_map, Set.mem_image] at hyS
  obtain ⟨z, hz, hzy⟩ := hyS
  rw [show (⟨y, hy⟩ : E) = z from Subtype.ext hzy.symm]
  exact hz

theorem half_mem (X : IntermediateField ℚ ℝ) {s t : ℝ} (hs : s ∈ X) (ht : t ∈ X) : (s + t) / 2 ∈ X := by
  have h2 : (2 : ℝ) ∈ X := by simpa using X.algebraMap_mem (2 : ℚ)
  exact div_mem (add_mem hs ht) h2

noncomputable def M : IntermediateField ℚ ℝ := F (LM.map Prod.fst)

instance M_nf : NumberField M := by
  obtain ⟨h, -⟩ := chain LM good_LM
  exact h

theorem M_bound : Bound M 26165522663340060 := by
  obtain ⟨h, hb⟩ := chain LM good_LM
  rw [LM_prod] at hb
  exact hb

theorem M_discr : |(NumberField.discr M : ℝ)| ≤ (Real.sqrt 26165522663340060) ^ Module.finrank ℚ M := by
  have hb := M_bound
  unfold Bound at hb
  have hpos : 0 < (26165522663340060 : ℕ) ^ Module.finrank ℚ M := by positivity
  have hle := Nat.le_of_dvd hpos hb
  have hle' : ((NumberField.discr M).natAbs : ℝ) ^ 2 ≤ ((26165522663340060 : ℕ) : ℝ) ^ Module.finrank ℚ M := by
    exact_mod_cast hle
  have key : (NumberField.discr M : ℝ) ^ 2 ≤ (Real.sqrt 26165522663340060 ^ Module.finrank ℚ M) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs] at hle'
    exact_mod_cast hle'
  calc |(NumberField.discr M : ℝ)| = Real.sqrt ((NumberField.discr M : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((Real.sqrt 26165522663340060 ^ Module.finrank ℚ M) ^ 2) := Real.sqrt_le_sqrt key
    _ = _ := Real.sqrt_sq (by positivity)

theorem sqrt_mem_M : ∀ q ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ), Real.sqrt q ∈ M := by
  have hθ : ∀ θ ∈ LM.map Prod.fst, θ ∈ M := fun θ h => mem_F _ _ h
  have s3 : Real.sqrt 3 ∈ M := hθ _ (by simp [LM, hub])
  have one_t : ∀ q : ℕ, (1 + Real.sqrt q) / 2 ∈ M → Real.sqrt q ∈ M := fun q h => by
    have := sub_mem (add_mem h h) (one_mem M)
    convert this using 1; ring
  have three_t : ∀ q : ℕ, (Real.sqrt 3 + Real.sqrt q) / 2 ∈ M → Real.sqrt q ∈ M := fun q h => by
    have := sub_mem (add_mem h h) s3
    convert this using 1; ring
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact_mod_cast s3
  · exact one_t _ (hθ _ (by simp [LM, hub]))
  · exact three_t _ (hθ _ (by simp [LM, hub]))
  · exact three_t _ (hθ _ (by simp [LM, hub]))
  · exact one_t _ (hθ _ (by simp [LM, hub]))
  · exact one_t _ (hθ _ (by simp [LM, hub]))
  · exact three_t _ (hθ _ (by simp [LM, hub]))
  · exact three_t _ (hθ _ (by simp [LM, hub]))
  · exact one_t _ (hθ _ (by simp [LM, hub]))
  · exact three_t _ (hθ _ (by simp [LM, hub]))
  · exact one_t _ (hθ _ (by simp [LM, hub]))
  · exact one_t _ (hθ _ (by simp [LM, hub]))
  · exact three_t _ (hθ _ (by simp [LM, hub]))


theorem quad_real (z b : ℂ) (c : ℝ) (hc : 0 ≤ c) (hb : (starRingEnd ℂ) b = b)
    (h : z ^ 2 - b * z - c = 0) : (starRingEnd ℂ) z = z := by
  have hbim : b.im = 0 := by
    have := congrArg Complex.im hb; simp at this; linarith
  rw [Complex.conj_eq_iff_im]
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [sq, hbim] at hre him
  by_contra hz
  have h2 : 2 * z.re - b.re = 0 := by
    have : z.im * (2 * z.re - b.re) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hz
    · exact h0
  have hb2 : b.re = 2 * z.re := by linarith
  rw [hb2] at hre
  have h4 : z.im * z.im ≤ 0 := by nlinarith [mul_self_nonneg z.re]
  exact hz (mul_self_eq_zero.mp (le_antisymm h4 (mul_self_nonneg _)))

theorem real_emb : ∀ L : List (ℝ × ℝ × ℤ × ℝ × ℕ), Good L → (∀ x ∈ L, (0 : ℤ) ≤ x.2.2.1) →
    ∀ (φ : F (L.map Prod.fst) →+* ℂ) (x : F (L.map Prod.fst)), (starRingEnd ℂ) (φ x) = φ x
  | [], _, _, φ, x => by
    obtain ⟨y, hy⟩ := x
    change y ∈ (⊥ : IntermediateField ℚ ℝ) at hy
    rw [IntermediateField.mem_bot] at hy
    obtain ⟨r, rfl⟩ := hy
    have : (⟨algebraMap ℚ ℝ r, IntermediateField.algebraMap_mem _ r⟩ : F (([] : List (ℝ × ℝ × ℤ × ℝ × ℕ)).map Prod.fst)) = (r : F (([] : List (ℝ × ℝ × ℤ × ℝ × ℕ)).map Prod.fst)) := by
      apply Subtype.ext; simp
    rw [this, map_ratCast]
    exact map_ratCast _ r
  | (θ, a, c, δ, q) :: l, ⟨hl, haK, hai, h1, h2, h3⟩, hc, φ, x => by
    set K := F (l.map Prod.fst)
    have hKE : K ≤ K ⊔ ℚ⟮θ⟯ := le_sup_left
    let E := K ⊔ ℚ⟮θ⟯
    let φ' : E →+* ℂ := φ
    let ψ : K →+* ℂ := φ'.comp (IntermediateField.inclusion hKE).toRingHom
    have ih := real_emb l hl (fun y hy => hc y (List.mem_cons_of_mem _ hy)) ψ
    let S0 : Subfield E := RingHom.eqLocusField φ' ((starRingEnd ℂ).comp φ')
    let S : IntermediateField ℚ E := S0.toIntermediateField (fun r => by
      show φ' (algebraMap ℚ E r) = (starRingEnd ℂ) (φ' (algebraMap ℚ E r))
      rw [show algebraMap ℚ E r = (r : E) from rfl, map_ratCast]
      exact (map_ratCast _ r).symm)
    have hmem : ∀ y : E, (starRingEnd ℂ) (φ' y) = φ' y → y ∈ S := fun y hy => hy.symm
    have htop : S = ⊤ := by
      apply top_of_map
      apply sup_le
      · intro k hk
        simp only [← SetLike.mem_coe, IntermediateField.coe_map, Set.mem_image]
        exact ⟨⟨k, hKE hk⟩, hmem _ (ih ⟨k, hk⟩), rfl⟩
      · rw [IntermediateField.adjoin_simple_le_iff]
        have hθE : θ ∈ E := (le_sup_right : ℚ⟮θ⟯ ≤ E) (IntermediateField.mem_adjoin_simple_self ℚ θ)
        simp only [← SetLike.mem_coe, IntermediateField.coe_map, Set.mem_image]
        refine ⟨⟨θ, hθE⟩, hmem _ ?_, rfl⟩
        have ha := ih ⟨a, haK⟩
        have heq : (⟨θ, hθE⟩ : E) ^ 2 - (IntermediateField.inclusion hKE ⟨a, haK⟩) * ⟨θ, hθE⟩ - (c : E) = 0 := by
          apply Subtype.ext; simp; linear_combination h1
        have := congrArg φ' heq
        simp only [map_sub, map_mul, map_pow, map_intCast, map_zero] at this
        apply quad_real _ _ (c : ℝ) (by exact_mod_cast hc _ List.mem_cons_self) ha
        rw [show ((c : ℝ) : ℂ) = (c : ℂ) by push_cast; rfl]
        exact this
    have hx : x ∈ S := by rw [htop]; trivial
    have hx' : φ' x = (starRingEnd ℂ) (φ' x) := hx
    exact hx'.symm

instance M_real : IsTotallyReal M := by
  rw [NumberField.isTotallyReal_iff]
  intro v
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  ext x
  have := real_emb LM good_LM (by simp [LM, hub]) v.embedding x
  rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
  exact this


noncomputable def rr (q : {q : ℕ // q ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ)}) : M :=
  ⟨Real.sqrt q.1, sqrt_mem_M q.1 q.2⟩

theorem rr_sq (q : {q : ℕ // q ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ)}) :
    (rr q) ^ 2 = (q.val : M) := by
  apply Subtype.ext
  simp [rr, sqrt_sq']

theorem rr_gen : Algebra.adjoin ℚ (Set.range rr) = ⊤ := by
  have hI : IntermediateField.adjoin ℚ (Set.range rr) = ⊤ := by
    apply top_of_map
    apply F_le
    have hs : ∀ q ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ),
        Real.sqrt q ∈ (IntermediateField.adjoin ℚ (Set.range rr)).map M.val := by
      intro q hq
      simp only [← SetLike.mem_coe, IntermediateField.coe_map, Set.mem_image]
      exact ⟨rr ⟨q, hq⟩, IntermediateField.subset_adjoin _ _ ⟨⟨q, hq⟩, rfl⟩, rfl⟩
    have h1 : (1 : ℝ) ∈ (IntermediateField.adjoin ℚ (Set.range rr)).map M.val := one_mem _
    have h3 : Real.sqrt 3 ∈ (IntermediateField.adjoin ℚ (Set.range rr)).map M.val := by
      exact_mod_cast hs 3 (by simp)
    simp only [LM, hub, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h3⟩
    all_goals first
      | exact half_mem _ h1 (by exact_mod_cast hs _ (by simp))
      | exact half_mem _ h3 (by exact_mod_cast hs _ (by simp))
  rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun x _ => Algebra.IsAlgebraic.isAlgebraic x), hI]
  rfl


open Ideal in
theorem e_ge_two (p : ℕ) (hp : p.Prime) (x : 𝓞 M)
    (hx : Ideal.span {((p : ℤ) : 𝓞 M)} = Ideal.span {x} ^ 2)
    (P : Ideal (𝓞 M)) [hP : P.IsPrime] (hpP : ((p : ℤ) : 𝓞 M) ∈ P) :
    2 ≤ ramificationIdx' (Ideal.span {(p : ℤ)}) P := by
  have hmap : Ideal.map (algebraMap ℤ (𝓞 M)) (Ideal.span {(p : ℤ)}) = Ideal.span {((p : ℤ) : 𝓞 M)} := by
    rw [Ideal.map_span, Set.image_singleton, eq_intCast]
  have hp0 : Ideal.map (algebraMap ℤ (𝓞 M)) (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hP0 : P ≠ ⊥ := by
    intro h; rw [h] at hpP
    simp only [Ideal.mem_bot] at hpP
    exact hp.ne_zero (by exact_mod_cast hpP)
  rw [IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hp0 hP hP0, hmap, hx,
    UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]
  have hxP : x ∈ P := by
    apply hP.mem_of_pow_mem 2
    have : x ^ 2 ∈ Ideal.span {x} ^ 2 := Ideal.pow_mem_pow (Ideal.mem_span_singleton_self x) 2
    rw [← hx] at this
    exact (Ideal.span_singleton_le_iff_mem P).mpr hpP this
  have hx0 : Ideal.span {x} ≠ 0 := by
    intro h; rw [Ideal.zero_eq_bot] at h; rw [h] at hx
    rw [Ideal.zero_eq_bot.symm.trans rfl] at hx
    apply hp0; rw [hmap, hx]; simp
  have hdvd : P ∣ Ideal.span {x} := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hxP)
  obtain ⟨Q, hQ, hPQ⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hx0
    ((Ideal.prime_of_isPrime hP0 hP).irreducible) hdvd
  rw [associated_iff_eq] at hPQ
  rw [← hPQ] at hQ
  have := Multiset.count_pos.mpr hQ
  omega


open Ideal in
theorem ram_eq_two (p : ℕ) (hp : p.Prime)
    (hlow : ∀ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 M),
      2 ≤ ramificationIdx' (Ideal.span {(p : ℤ)}) P)
    (hv : ∀ k, p ^ k ∣ (NumberField.discr M).natAbs → 2 * k ≤ Module.finrank ℚ M) :
    ∀ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 M),
      ramificationIdx' (Ideal.span {(p : ℤ)}) P = 2 := by
  classical
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  haveI hpm : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr hpz).isMaximal hp0
  set s := IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 M) with hs
  have mem : ∀ P ∈ s, P.IsPrime ∧ P.LiesOver (Ideal.span {(p : ℤ)}) := fun P hP =>
    (IsDedekindDomain.mem_primesOverFinset_iff hp0 _).mp hP
  have hne : ∀ P ∈ s, P ≠ ⊥ := fun P hP => by
    haveI := (mem P hP).2
    exact Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
  have hmax : ∀ P ∈ s, P.IsMaximal := fun P hP => (mem P hP).1.isMaximal (hne P hP)
  have hsum := Ideal.sum_ramification_inertia (R := ℤ) (S := 𝓞 M) (K := ℚ) (L := M) hp0
  set e := fun P : Ideal (𝓞 M) => ramificationIdx' (Ideal.span {(p : ℤ)}) P
  set f := fun P : Ideal (𝓞 M) => inertiaDeg' (Ideal.span {(p : ℤ)}) P
  have hdif : ∏ P ∈ s, P ^ (e P - 1) ∣ differentIdeal ℤ (𝓞 M) := by
    apply Finset.prod_dvd_of_coprime
    · intro P hP Q hQ hPQ
      exact ((Ideal.isCoprime_iff_sup_eq).mpr ((hmax P hP).coprime_of_ne (hmax Q hQ) hPQ)).pow
    · intro P hP
      haveI := (mem P hP).1
      exact pow_sub_one_dvd_differentIdeal ℤ P (e P) hp0
        (Ideal.dvd_iff_le.mpr Ideal.le_pow_ramificationIdx')
  have hN := map_dvd Ideal.absNorm hdif
  rw [NumberField.absNorm_differentIdeal (K := M), map_prod] at hN
  have hprod : ∏ P ∈ s, Ideal.absNorm (P ^ (e P - 1)) = p ^ (∑ P ∈ s, f P * (e P - 1)) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro P hP
    haveI := (mem P hP).2
    rw [map_pow, Ideal.absNorm_eq_pow_inertiaDeg' P hp, ← pow_mul]
  rw [hprod] at hN
  have h2 := hv _ hN
  have hsum' : ∑ Q ∈ s, e Q * f Q = Module.finrank ℚ M := hsum
  have hlow' : ∀ Q ∈ s, 2 ≤ e Q := fun Q hQ => hlow Q hQ
  intro P hP
  show e P = 2
  by_contra hP2
  have hle : ∀ Q ∈ s, e Q * f Q ≤ 2 * (f Q * (e Q - 1)) := by
    intro Q hQ
    have := hlow' Q hQ
    have h3 : e Q ≤ 2 * (e Q - 1) := by omega
    calc e Q * f Q = f Q * e Q := mul_comm _ _
      _ ≤ f Q * (2 * (e Q - 1)) := Nat.mul_le_mul_left _ h3
      _ = 2 * (f Q * (e Q - 1)) := by ring
  have hlt : e P * f P < 2 * (f P * (e P - 1)) := by
    have := hlow' P hP
    have h3 : e P < 2 * (e P - 1) := by
      have : e P ≠ 2 := hP2
      omega
    haveI := (mem P hP).1
    haveI := (mem P hP).2
    have hf : 0 < f P := Nat.pos_of_ne_zero (Ideal.inertiaDeg'_ne_zero _ P)
    calc e P * f P = f P * e P := mul_comm _ _
      _ < f P * (2 * (e P - 1)) := Nat.mul_lt_mul_of_pos_left h3 hf
      _ = 2 * (f P * (e P - 1)) := by ring
  have := Finset.sum_lt_sum hle ⟨P, hP, hlt⟩
  rw [← Finset.mul_sum] at this
  omega


theorem hv_of (p m : ℕ) (hp : p.Prime) (hN : p * m = 26165522663340060) (hcop : Nat.Coprime p m) :
    ∀ k, p ^ k ∣ (NumberField.discr M).natAbs → 2 * k ≤ Module.finrank ℚ M := by
  intro k hk
  have hb := M_bound
  unfold Bound at hb
  have h1 : p ^ (2 * k) ∣ p ^ Module.finrank ℚ M * m ^ Module.finrank ℚ M := by
    rw [← mul_pow, hN, pow_mul', ]
    exact (pow_dvd_pow_of_dvd hk 2).trans (by simpa [pow_two] using hb)
  have h2 : p ^ (2 * k) ∣ p ^ Module.finrank ℚ M :=
    (Nat.Coprime.pow _ _ hcop).dvd_of_dvd_mul_right h1
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h2

theorem ram_odd (p m : ℕ) (hp : p.Prime) (hN : p * m = 26165522663340060) (hcop : Nat.Coprime p m)
    (hsq : Real.sqrt p ∈ M) :
    ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M), P.ramificationIdx ℤ = 2 := by
  have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  haveI hpm : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)).isMaximal hp0
  let x : 𝓞 M := ⟨⟨Real.sqrt p, hsq⟩,
    (isIntegral_algHom_iff M.val.toRingHom.toIntAlgHom Subtype.val_injective).mp (sqrt_int p)⟩
  have hx2 : x ^ 2 = ((p : ℤ) : 𝓞 M) := by
    apply RingOfIntegers.ext; apply Subtype.ext
    push_cast
    exact sqrt_sq' p
  have hx : Ideal.span {((p : ℤ) : 𝓞 M)} = Ideal.span {x} ^ 2 := by
    rw [Ideal.span_singleton_pow, hx2]
  have hlow : ∀ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 M),
      2 ≤ Ideal.ramificationIdx' (Ideal.span {(p : ℤ)}) P := by
    intro P hP
    obtain ⟨h1, h2⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hp0 _).mp hP
    apply e_ge_two p hp x hx P
    have := Ideal.over_def P (Ideal.span {(p : ℤ)})
    have hpm : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
    rw [this, Ideal.mem_comap] at hpm
    simpa using hpm
  have key := ram_eq_two p hp hlow (hv_of p m hp hN hcop)
  intro P hP
  obtain ⟨h1, h2⟩ := hP
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(p : ℤ)}) P hp0]
  exact key P ((IsDedekindDomain.mem_primesOverFinset_iff hp0 _).mpr ⟨h1, h2⟩)

theorem ram_big (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ 26165522663340060) :
    ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M), P.ramificationIdx ℤ = 1 := by
  have hnd : ¬ (p : ℤ) ∣ NumberField.discr M := by
    intro h
    have h1 : p ∣ (NumberField.discr M).natAbs := Int.natCast_dvd.mp h
    have hb := M_bound
    unfold Bound at hb
    have h2 : p ∣ 26165522663340060 ^ Module.finrank ℚ M :=
      (h1.trans (dvd_pow_self _ two_ne_zero)).trans hb
    exact hpN (hp.dvd_of_dvd_pow h2)
  have hun := (NumberField.not_dvd_discr_iff_forall_mem M (𝓞 M) (Nat.prime_iff_prime_int.mp hp)).mp hnd
  intro P hP
  obtain ⟨h1, h2⟩ := hP
  have hpP : ((p : ℤ) : 𝓞 M) ∈ P := by
    have := Ideal.over_def P (Ideal.span {(p : ℤ)})
    have hpm : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
    rw [this, Ideal.mem_comap] at hpm
    simpa using hpm
  haveI := hun P h1 hpP
  exact Ideal.ramificationIdx_eq_one P ℤ


noncomputable def LM1 : List (ℝ × ℝ × ℤ × ℝ × ℕ) :=
  [hub 1 (Real.sqrt 41) 41 10, hub 1 (Real.sqrt 37) 37 9, hub 1 (Real.sqrt 29) 29 7,
   hub 1 (Real.sqrt 17) 17 4, hub 1 (Real.sqrt 13) 13 3, hub 1 (Real.sqrt 5) 5 1,
   hub (Real.sqrt 21) (Real.sqrt 129) 129 27, hub (Real.sqrt 21) (Real.sqrt 93) 93 18,
   hub (Real.sqrt 21) (Real.sqrt 69) 69 12, hub (Real.sqrt 21) (Real.sqrt 57) 57 9,
   hub (Real.sqrt 21) (Real.sqrt 33) 33 3, hub 1 (Real.sqrt 21) 21 5]

theorem good_LM1 : Good LM1 := by
  have base : Good [hub 1 (Real.sqrt 21) 21 5] :=
    good_hub [] 1 _ 1 21 5 trivial (one_mem _) isIntegral_one (by norm_num) (sqrt_sq' 21) (by norm_num)
  have m21 : ∀ l : List (ℝ × ℝ × ℤ × ℝ × ℕ),
      (1 + Real.sqrt 21) / 2 ∈ l.map Prod.fst → Real.sqrt 21 ∈ F (l.map Prod.fst) := fun l h => by
    have := mem_F _ _ h
    have h2 := sub_mem (add_mem this this) (one_mem (F (l.map Prod.fst)))
    convert h2 using 1; ring
  have s21 := sqrt_int 21
  have q21 := sqrt_sq' 21
  unfold LM1
  refine good_hub _ _ _ 1 _ _ ?_ (one_mem _) isIntegral_one (by norm_num) (sqrt_sq' 41) (by norm_num)
  refine good_hub _ _ _ 1 _ _ ?_ (one_mem _) isIntegral_one (by norm_num) (sqrt_sq' 37) (by norm_num)
  refine good_hub _ _ _ 1 _ _ ?_ (one_mem _) isIntegral_one (by norm_num) (sqrt_sq' 29) (by norm_num)
  refine good_hub _ _ _ 1 _ _ ?_ (one_mem _) isIntegral_one (by norm_num) (sqrt_sq' 17) (by norm_num)
  refine good_hub _ _ _ 1 _ _ ?_ (one_mem _) isIntegral_one (by norm_num) (sqrt_sq' 13) (by norm_num)
  refine good_hub _ _ _ 1 _ _ ?_ (one_mem _) isIntegral_one (by norm_num) (sqrt_sq' 5) (by norm_num)
  refine good_hub _ _ _ 21 _ _ ?_ (m21 _ (by simp [hub])) s21 q21 (sqrt_sq' 129) (by norm_num)
  refine good_hub _ _ _ 21 _ _ ?_ (m21 _ (by simp [hub])) s21 q21 (sqrt_sq' 93) (by norm_num)
  refine good_hub _ _ _ 21 _ _ ?_ (m21 _ (by simp [hub])) s21 q21 (sqrt_sq' 69) (by norm_num)
  refine good_hub _ _ _ 21 _ _ ?_ (m21 _ (by simp [hub])) s21 q21 (sqrt_sq' 57) (by norm_num)
  refine good_hub _ _ _ 21 _ _ base (m21 _ (by simp [hub])) s21 q21 (sqrt_sq' 33) (by norm_num)

noncomputable def M1 : IntermediateField ℚ ℝ := F (LM1.map Prod.fst)

instance M1_nf : NumberField M1 := by
  obtain ⟨h, -⟩ := chain LM1 good_LM1
  exact h

theorem M1_odd : ¬ (2 : ℤ) ∣ NumberField.discr M1 := by
  obtain ⟨h, hb⟩ := chain LM1 good_LM1
  have hp : (LM1.map (fun x => x.2.2.2.2)).prod = 1589555501797908645 := by simp [LM1, hub]
  rw [hp] at hb
  unfold Bound at hb
  intro h2
  have h1 : 2 ∣ (NumberField.discr M1).natAbs := Int.natCast_dvd.mp (by exact_mod_cast h2)
  have h3 : 2 ∣ 1589555501797908645 ^ Module.finrank ℚ M1 :=
    (h1.trans (dvd_pow_self _ two_ne_zero)).trans hb
  have := Nat.prime_two.dvd_of_dvd_pow h3
  omega


theorem sqrt_prod (a b : ℕ) : Real.sqrt ((a * b : ℕ) : ℝ) = Real.sqrt a * Real.sqrt b := by
  push_cast; exact Real.sqrt_mul (Nat.cast_nonneg _) _

theorem M1_le_M : M1 ≤ M := by
  apply F_le
  have hs := sqrt_mem_M
  have h1 : (1 : ℝ) ∈ M := one_mem _
  have h21 : Real.sqrt 21 ∈ M := by
    rw [show (21 : ℝ) = ((3 * 7 : ℕ) : ℝ) by norm_num, sqrt_prod]
    exact mul_mem (by exact_mod_cast hs 3 (by simp)) (by exact_mod_cast hs 7 (by simp))
  have h3q : ∀ q ∈ ([11, 19, 23, 31, 43] : List ℕ), Real.sqrt ((3 * q : ℕ) : ℝ) ∈ M := by
    intro q hq
    rw [sqrt_prod]
    exact mul_mem (by exact_mod_cast hs 3 (by simp)) (hs q (by simp at hq ⊢; omega))
  simp only [LM1, hub, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  have g3 : ∀ q ∈ ([11, 19, 23, 31, 43] : List ℕ), ∀ r : ℝ, r = 3 * q →
      (Real.sqrt 21 + Real.sqrt r) / 2 ∈ M := fun q hq r hr => by
    have := h3q q hq
    push_cast at this
    rw [hr]; exact half_mem _ h21 this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, g3 43 (by simp) _ (by norm_num), g3 31 (by simp) _ (by norm_num),
    g3 23 (by simp) _ (by norm_num), g3 19 (by simp) _ (by norm_num), g3 11 (by simp) _ (by norm_num),
    half_mem _ h1 h21⟩
  all_goals exact half_mem _ h1 (by exact_mod_cast hs _ (by simp))

theorem M_le : M ≤ M1 ⊔ ℚ⟮Real.sqrt 3⟯ := by
  apply F_le
  have hθ : ∀ θ ∈ LM1.map Prod.fst, θ ∈ M1 ⊔ ℚ⟮Real.sqrt 3⟯ := fun θ h =>
    (le_sup_left : M1 ≤ M1 ⊔ ℚ⟮Real.sqrt 3⟯) (mem_F _ _ h)
  have s3 : Real.sqrt 3 ∈ M1 ⊔ ℚ⟮Real.sqrt 3⟯ :=
    (le_sup_right : ℚ⟮Real.sqrt 3⟯ ≤ M1 ⊔ ℚ⟮Real.sqrt 3⟯) (IntermediateField.mem_adjoin_simple_self ℚ _)
  have h1 : (1 : ℝ) ∈ M1 ⊔ ℚ⟮Real.sqrt 3⟯ := one_mem _
  have h21 : Real.sqrt 21 ∈ M1 ⊔ ℚ⟮Real.sqrt 3⟯ := by
    have := hθ ((1 + Real.sqrt 21) / 2) (by simp [LM1, hub])
    have h2 := sub_mem (add_mem this this) h1
    convert h2 using 1; ring
  have h3q : ∀ q : ℕ, (Real.sqrt 21 + Real.sqrt (3 * q)) / 2 ∈ M1 ⊔ ℚ⟮Real.sqrt 3⟯ →
      Real.sqrt q ∈ M1 ⊔ ℚ⟮Real.sqrt 3⟯ := fun q h => by
    have h2 := sub_mem (add_mem h h) h21
    have h4 := div_mem h2 s3
    convert h4 using 1
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    rw [show (3 * (q : ℝ)) = ((3 * q : ℕ) : ℝ) by push_cast; ring, sqrt_prod]
    field_simp
    push_cast
    ring
  have h7 : Real.sqrt 7 ∈ M1 ⊔ ℚ⟮Real.sqrt 3⟯ := by
    have h4 := div_mem h21 s3
    convert h4 using 1
    rw [show (21 : ℝ) = ((3 * 7 : ℕ) : ℝ) by norm_num, sqrt_prod]
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  simp only [LM, hub, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  refine ⟨hθ _ (by simp [LM1, hub]), hθ _ (by simp [LM1, hub]), hθ _ (by simp [LM1, hub]),
    hθ _ (by simp [LM1, hub]), hθ _ (by simp [LM1, hub]), hθ _ (by simp [LM1, hub]),
    half_mem _ s3 (h3q 43 (by norm_num; exact hθ _ (by simp [LM1, hub]))),
    half_mem _ s3 (h3q 31 (by norm_num; exact hθ _ (by simp [LM1, hub]))),
    half_mem _ s3 (h3q 23 (by norm_num; exact hθ _ (by simp [LM1, hub]))),
    half_mem _ s3 (h3q 19 (by norm_num; exact hθ _ (by simp [LM1, hub]))),
    half_mem _ s3 (h3q 11 (by norm_num; exact hθ _ (by simp [LM1, hub]))),
    half_mem _ s3 h7, s3⟩


theorem gen_top' (K L : IntermediateField ℚ ℝ) (hKL : K ≤ L) (θ : ℝ) (hθL : θ ∈ L)
    (hL : L ≤ K ⊔ ℚ⟮θ⟯) :
    letI : Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
    IntermediateField.adjoin K {(⟨θ, hθL⟩ : L)} = ⊤ := by
  letI : Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  rw [eq_top_iff]
  rintro ⟨y, hy⟩ -
  let E := IntermediateField.adjoin K {(⟨θ, hθL⟩ : L)}
  have hK : K ≤ ((E.restrictScalars ℚ).map L.val) := fun k hk => by
    simp only [← SetLike.mem_coe, IntermediateField.coe_map, Set.mem_image]
    exact ⟨⟨k, hKL hk⟩, E.algebraMap_mem ⟨k, hk⟩, rfl⟩
  have hθE : θ ∈ ((E.restrictScalars ℚ).map L.val) := by
    simp only [← SetLike.mem_coe, IntermediateField.coe_map, Set.mem_image]
    exact ⟨⟨θ, hθL⟩, IntermediateField.mem_adjoin_simple_self K _, rfl⟩
  have hLE : L ≤ ((E.restrictScalars ℚ).map L.val) :=
    hL.trans (sup_le hK (IntermediateField.adjoin_simple_le_iff.mpr hθE))
  have hyE := hLE hy
  simp only [← SetLike.mem_coe, IntermediateField.coe_map, Set.mem_image] at hyE
  obtain ⟨z, hz, hzy⟩ := hyE
  rw [show (⟨y, hy⟩ : L) = z from Subtype.ext hzy.symm]
  exact hz

theorem fr_M1 :
    letI : Algebra M1 M := (IntermediateField.inclusion M1_le_M).toAlgebra
    Module.finrank M1 M ≤ 2 := by
  letI : Algebra M1 M := (IntermediateField.inclusion M1_le_M).toAlgebra
  haveI : IsScalarTower ℚ M1 M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional M1 M := Module.Finite.of_restrictScalars_finite ℚ M1 M
  have h3 : Real.sqrt 3 ∈ M := by exact_mod_cast sqrt_mem_M 3 (by simp)
  have hint : IsIntegral M1 (⟨Real.sqrt 3, h3⟩ : M) := .of_finite M1 _
  have htop := gen_top' M1 M M1_le_M (Real.sqrt 3) h3 M_le
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint]
  have hp : (X ^ 2 - C 3 : M1[X]) ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow_sub_C] at this
    simp at this
  have hroot : aeval (⟨Real.sqrt 3, h3⟩ : M) (X ^ 2 - C 3 : M1[X]) = 0 := by
    apply Subtype.ext
    simp
    have := sqrt_sq' 3
    push_cast at this
    rw [show ((algebraMap M1 M 3 : M) : ℝ) = 3 from rfl]
    linarith
  have hd := natDegree_le_of_dvd (minpoly.dvd M1 _ hroot) hp
  rw [natDegree_X_pow_sub_C] at hd
  exact hd


theorem ram_2 : ∀ P ∈ (Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 M), P.ramificationIdx ℤ = 2 := by
  have hp0 : Ideal.span {((2 : ℕ) : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; norm_num
  haveI hpm : (Ideal.span {((2 : ℕ) : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by norm_num)).mpr (Nat.prime_iff_prime_int.mp Nat.prime_two)).isMaximal hp0
  intro P hP
  obtain ⟨hPp, hPl⟩ := hP
  have h3 : Real.sqrt 3 ∈ M := by exact_mod_cast sqrt_mem_M 3 (by simp)
  let s3 : 𝓞 M := ⟨⟨Real.sqrt 3, h3⟩,
    (isIntegral_algHom_iff M.val.toRingHom.toIntAlgHom Subtype.val_injective).mp (sqrt_int 3)⟩
  have hs3 : ((s3 : M) : ℝ) = Real.sqrt 3 := rfl
  have q3 : Real.sqrt 3 ^ 2 = 3 := by have := sqrt_sq' 3; push_cast at this; exact this
  have toR : ∀ a b : 𝓞 M, ((a : M) : ℝ) = ((b : M) : ℝ) → a = b := fun a b h =>
    RingOfIntegers.ext (Subtype.ext h)
  have two : (2 : 𝓞 M) = 1 + 1 := by norm_num
  have huv : (2 + s3) * (2 - s3) = 1 := by
    rw [two]; apply toR; push_cast; rw [hs3]; nlinarith
  have hx2 : (1 + s3) ^ 2 = 2 * (2 + s3) := by
    rw [two]; apply toR; push_cast; rw [hs3]; nlinarith
  have hx : Ideal.span {(((2 : ℕ) : ℤ) : 𝓞 M)} = Ideal.span {1 + s3} ^ 2 := by
    rw [Ideal.span_singleton_pow, hx2,
      Ideal.span_singleton_mul_right_unit (isUnit_iff_exists_inv.mpr ⟨_, huv⟩)]
    norm_num
  have hpP : (((2 : ℕ) : ℤ) : 𝓞 M) ∈ P := by
    have := Ideal.over_def P (Ideal.span {((2 : ℕ) : ℤ)})
    have hpm' : ((2 : ℕ) : ℤ) ∈ Ideal.span {((2 : ℕ) : ℤ)} := Ideal.mem_span_singleton_self _
    rw [this, Ideal.mem_comap] at hpm'
    simpa using hpm'
  have hlow := e_ge_two 2 Nat.prime_two (1 + s3) hx P hpP
  -- the tower through M1
  letI : Algebra M1 M := (IntermediateField.inclusion M1_le_M).toAlgebra
  haveI : IsScalarTower ℚ M1 M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : NoZeroSMulDivisors (𝓞 M1) (𝓞 M) :=
    ⟨fun {c x} h => by
      rw [Algebra.smul_def] at h
      rcases mul_eq_zero.mp h with h | h
      · left
        exact (FaithfulSMul.algebraMap_injective (𝓞 M1) (𝓞 M)) (by rw [h, map_zero])
      · right
        exact h⟩
  let P1 := P.under (𝓞 M1)
  haveI : P.LiesOver P1 := ⟨rfl⟩
  haveI : P1.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := Ideal.LiesOver.tower_bot P P1 _
  have htower := Ideal.ramificationIdx'_algebra_tower' (Ideal.span {((2 : ℕ) : ℤ)}) P1 P
  have hP10 : P1 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P1
  haveI : P1.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP10
  have he1 : Ideal.ramificationIdx' (Ideal.span {((2 : ℕ) : ℤ)}) P1 = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ P1 hp0]
    have hun := (NumberField.not_dvd_discr_iff_forall_mem M1 (𝓞 M1)
      (Nat.prime_iff_prime_int.mp Nat.prime_two)).mp (by exact_mod_cast M1_odd)
    have h2P1 : (((2 : ℕ) : ℤ) : 𝓞 M1) ∈ P1 := by
      have := Ideal.over_def P1 (Ideal.span {((2 : ℕ) : ℤ)})
      have hpm' : ((2 : ℕ) : ℤ) ∈ Ideal.span {((2 : ℕ) : ℤ)} := Ideal.mem_span_singleton_self _
      rw [this, Ideal.mem_comap] at hpm'
      simpa using hpm'
    haveI := hun P1 inferInstance (by exact_mod_cast h2P1)
    exact Ideal.ramificationIdx_eq_one P1 ℤ
  have hle : Ideal.ramificationIdx' P1 P ≤ 2 :=
    (Ideal.ramificationIdx_le_finrank (𝓞 M) M1 M P).trans fr_M1
  have hfin : Ideal.ramificationIdx' (Ideal.span {((2 : ℕ) : ℤ)}) P = 2 := by
    rw [htower, he1, one_mul] at hlow ⊢
    omega
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (R := ℤ) (S := 𝓞 M) (p := Ideal.span {((2 : ℕ) : ℤ)}) (q := P) hp0]
  exact hfin

end OMA.SawinDisc

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H2_R1_H1_R1.H1
  intro T S
  refine ⟨OMA.SawinDisc.M, inferInstance, inferInstance, inferInstance, OMA.SawinDisc.rr,
    OMA.SawinDisc.rr_sq, OMA.SawinDisc.rr_gen, OMA.SawinDisc.M_discr, ?_⟩
  intro p hp P hP
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hp
  have odd := fun (q m : ℕ) (hq : q.Prime) (hN : q * m = 26165522663340060) (hc : Nat.Coprime q m)
    (hm : q ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ)) =>
    OMA.SawinDisc.ram_odd q m hq hN hc (OMA.SawinDisc.sqrt_mem_M q hm)
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [if_pos (by norm_num)]; exact OMA.SawinDisc.ram_2 P hP
  · rw [if_pos (by norm_num)]; exact odd 3 8721840887780020 (by norm_num) (by norm_num) (by norm_num) (by simp) P hP
  · rw [if_pos (by norm_num)]; exact odd 5 5233104532668012 (by norm_num) (by norm_num) (by norm_num) (by simp) P hP
  · rw [if_pos (by norm_num)]; exact odd 7 3737931809048580 (by norm_num) (by norm_num) (by norm_num) (by simp) P hP
  · rw [if_pos (by norm_num)]; exact odd 11 2378683878485460 (by norm_num) (by norm_num) (by norm_num) (by simp) P hP
  · rw [if_pos (by norm_num)]; exact odd 13 2012732512564620 (by norm_num) (by norm_num) (by norm_num) (by simp) P hP
  · rw [if_pos (by norm_num)]; exact odd 17 1539148391961180 (by norm_num) (by norm_num) (by norm_num) (by simp) P hP
  · rw [if_pos (by norm_num)]; exact odd 19 1377132771754740 (by norm_num) (by norm_num) (by norm_num) (by simp) P hP
  · rw [if_pos (by norm_num)]; exact odd 23 1137631420145220 (by norm_num) (by norm_num) (by norm_num) (by simp) P hP
  · rw [if_pos (by norm_num)]; exact odd 29 902259402184140 (by norm_num) (by norm_num) (by norm_num) (by simp) P hP
  all_goals rw [if_neg (by norm_num)]
  all_goals exact OMA.SawinDisc.ram_big _ (by norm_num) (by norm_num) P hP
