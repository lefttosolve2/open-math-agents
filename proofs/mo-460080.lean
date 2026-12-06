import OMAStatements.S_mo_460080
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace OMA.S_mo_460080

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]

@[simp] private theorem teich_mul (a b : R) : teich p (a * b) = teich p a * teich p b := by
  simp [teich]

@[simp] private theorem teich_zero : teich p (0 : R) = 0 := by simp [teich]

@[simp] private theorem teich_one : teich p (1 : R) = 1 := by simp [teich]

@[simp] private theorem layer_zero : layer p (0 : R) = 0 := by simp [layer]

@[simp] private theorem digits_zero_left (b : R) : digits p 0 b = layer p b := by simp [digits]

@[simp] private theorem digits_zero_right (a : R) : digits p a 0 = teich p a := by simp [digits]

private theorem digits_coords (a b : R) :
    (digits p a b).coeff 0 = a ∧ (digits p a b).coeff 1 = b ^ p := by
  have hd (n : ℕ) : (WittVector.teichmuller p a).coeff n = 0 ∨
      (WittVector.teichmuller p b * p).coeff n = 0 := by
    by_cases h : n = 0
    · subst n
      exact Or.inr (WittVector.mul_charP_coeff_zero _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos p a n (Nat.pos_of_ne_zero h))
  have h : digits p a b = WittVector.truncate 2
      (WittVector.teichmuller p a + WittVector.teichmuller p b * (p : WittVector p R)) := by
    simp [digits, layer, teich]
  rw [h]
  constructor
  · rw [WittVector.coeff_truncate]
    change (_ : WittVector p R).coeff 0 = a
    rw [WittVector.coeff_add_of_disjoint 0 _ _ hd]
    simp [WittVector.mul_charP_coeff_zero]
  · rw [WittVector.coeff_truncate]
    change (_ : WittVector p R).coeff 1 = b ^ p
    rw [WittVector.coeff_add_of_disjoint 1 _ _ hd]
    rw [WittVector.teichmuller_coeff_pos p a 1 (by decide), zero_add]
    exact (WittVector.mul_charP_coeff_succ (WittVector.teichmuller p b) 0).trans
      (congrArg (fun x : R => x ^ p) (WittVector.teichmuller_coeff_zero p b))

private theorem digits_surj (x : TruncatedWittVector p 2 R) : ∃ a b : R, digits p a b = x := by
  let b := (frobeniusEquiv R p).symm (x.coeff 1)
  have hb : b ^ p = x.coeff 1 := (frobeniusEquiv R p).apply_symm_apply (x.coeff 1)
  refine ⟨x.coeff 0, b, TruncatedWittVector.ext ?_⟩
  intro i
  fin_cases i
  · exact (digits_coords (x.coeff 0) b).1
  · exact (digits_coords (x.coeff 0) b).2.trans hb

private theorem layer_inj {a b : R} (h : (layer p a : TruncatedWittVector p 2 R) = layer p b) : a = b := by
  apply (frobeniusEquiv R p).injective
  change a ^ p = b ^ p
  have ha : (layer p a : TruncatedWittVector p 2 R).coeff 1 = a ^ p := by simpa only [digits_zero_left] using
    (digits_coords (0 : R) a).2
  have hb : (layer p b : TruncatedWittVector p 2 R).coeff 1 = b ^ p := by simpa only [digits_zero_left] using
    (digits_coords (0 : R) b).2
  exact ha.symm.trans ((congrArg (TruncatedWittVector.coeff 1) h).trans hb)

private theorem trunc_mul_p (x : WittVector p R) :
    (WittVector.truncate 2 x : TruncatedWittVector p 2 R) * p = layer p (x.coeff 0) := by
  rw [← map_natCast (WittVector.truncate (p := p) (R := R) 2) p, ← map_mul]
  apply TruncatedWittVector.ext
  intro i
  rw [← digits_zero_left]
  fin_cases i
  · exact (WittVector.mul_charP_coeff_zero x).trans (digits_coords 0 (x.coeff 0)).1.symm
  · exact (WittVector.mul_charP_coeff_succ x 0).trans (digits_coords 0 (x.coeff 0)).2.symm

private theorem layer_add (a b : R) : (layer p (a + b) : TruncatedWittVector p 2 R) = layer p a + layer p b := by
  symm
  rw [layer, layer, ← add_mul]
  simpa [teich, WittVector.add_coeff_zero] using trunc_mul_p
    (WittVector.teichmuller p a + WittVector.teichmuller p b)

private theorem layer_neg (a : R) : (layer p (-a) : TruncatedWittVector p 2 R) = -layer p a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← layer_add, neg_add_cancel, layer_zero]

private theorem layer_sub (a b : R) : (layer p (a - b) : TruncatedWittVector p 2 R) = layer p a - layer p b := by
  rw [sub_eq_add_neg, layer_add, layer_neg, sub_eq_add_neg]

private theorem teich_mul_layer (a b : R) : (teich p a : TruncatedWittVector p 2 R) * layer p b = layer p (a * b) := by
  rw [layer, layer, ← mul_assoc, teich_mul]

private theorem p_sq_zero : ((p : TruncatedWittVector p 2 R) ^ 2) = 0 := by
  have h : WittVector.truncate 2 (((p : WittVector p R)) ^ 2) = (0 : TruncatedWittVector p 2 R) := by
    rw [← RingHom.mem_ker, WittVector.mem_ker_truncate]
    intro i hi
    exact WittVector.coeff_p_pow_eq_zero p R (Nat.ne_of_lt hi)
  simpa using h

private theorem layer_mul_layer (a b : R) : (layer p a : TruncatedWittVector p 2 R) * layer p b = 0 := by
  calc
    (layer p a : TruncatedWittVector p 2 R) * layer p b = (teich p a * teich p b) * (p : TruncatedWittVector p 2 R)^2 := by unfold layer; ring
    _ = 0 := by rw [p_sq_zero, mul_zero]

private theorem p_mul_digits (a b : R) : (p : TruncatedWittVector p 2 R) * digits p a b = layer p a := by
  have hp : (p : TruncatedWittVector p 2 R) = layer p (1 : R) := by simp [layer, teich]
  rw [digits, mul_add, ← mul_comm (teich p a), ← layer, hp, layer_mul_layer, add_zero]

private theorem mul_digits (a b c d : R) :
    (digits p a b : TruncatedWittVector p 2 R) * digits p c d = digits p (a * c) (a * d + c * b) := by
  simp only [digits, add_mul, mul_add, layer_mul_layer, add_zero, teich_mul_layer,
    teich_mul, layer_add]
  rw [mul_comm (layer p b), teich_mul_layer]
  abel

private theorem add_carry (a b : R) :
    ∃ c : R, teich p a + teich p b = (teich p (a + b) : TruncatedWittVector p 2 R) + layer p c := by
  let x : TruncatedWittVector p 2 R := teich p a + teich p b - teich p (a + b)
  obtain ⟨u, c, hc⟩ := digits_surj x
  have h0 : x.coeff 0 = 0 := by
    simp only [x, teich, ← map_add, ← map_sub, WittVector.coeff_truncate]
    change WittVector.constantCoeff
      (WittVector.teichmuller p a + WittVector.teichmuller p b -
        WittVector.teichmuller p (a + b)) = 0
    rw [map_sub, map_add]
    simp [WittVector.constantCoeff]
  have hu : u = 0 := by
    rw [← h0, ← hc]
    exact (digits_coords u c).1.symm
  subst u
  rw [digits_zero_left] at hc
  exact ⟨c, by dsimp only [x] at hc; rw [hc]; abel⟩

variable [IsDomain R] [ValuationRing R]

private theorem factor_carry (a u : R) :
    ∃ c ∈ Ideal.span {a}, teich p a + teich p (a * u) = (teich p (a + a * u) : TruncatedWittVector p 2 R) + layer p c := by
  obtain ⟨c, hc⟩ := add_carry (1 : R) u
  refine ⟨a * c, (Ideal.span {a}).mul_mem_right c (Ideal.subset_span (by simp)), ?_⟩
  calc
    teich p a + teich p (a * u) = (teich p a : TruncatedWittVector p 2 R) * (teich p 1 + teich p u) := by
      rw [mul_add, teich_one, mul_one, teich_mul]
    _ = teich p a * (teich p (1 + u) + layer p c) := by rw [hc]
    _ = _ := by rw [mul_add, teich_mul_layer, ← teich_mul, mul_add, mul_one]

private theorem carry_mem (I : Ideal R) {a b : R} (ha : a ∈ I) (hb : b ∈ I) :
    ∃ c ∈ I, teich p a + teich p b = (teich p (a + b) : TruncatedWittVector p 2 R) + layer p c := by
  obtain ⟨u, hu | hu⟩ := PreValuationRing.cond a b
  · subst b
    obtain ⟨c, hmem, hc⟩ := factor_carry (p := p) a u
    exact ⟨c, (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)) hmem, hc⟩
  · subst a
    obtain ⟨c, hmem, hc⟩ := factor_carry (p := p) b u
    exact ⟨c, (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb)) hmem,
      by rw [add_comm (teich p (b * u)), add_comm (b * u) b]; exact hc⟩

private theorem add_digits_carry (I : Ideal R) {a c : R} (ha : a ∈ I) (hc : c ∈ I)
    (b d : R) : ∃ u ∈ I, digits p a b + digits p c d = (digits p (a + c) (b + d + u) : TruncatedWittVector p 2 R) := by
  obtain ⟨u, hu, h⟩ := carry_mem I ha hc
  refine ⟨u, hu, ?_⟩
  simp only [digits, layer_add]
  calc
    teich p a + layer p b + (teich p c + layer p d) = (teich p a + teich p c) + (layer p b + layer p d) := by abel
    _ = _ := by rw [h]; abel

private theorem digits_inj {a b c d : R} (h : (digits p a b : TruncatedWittVector p 2 R) = digits p c d) :
    a = c ∧ b = d := by
  constructor
  · exact (digits_coords a b).1.symm.trans (h ▸ (digits_coords c d).1)
  · apply (frobeniusEquiv R p).injective
    change b ^ p = d ^ p
    exact (digits_coords a b).2.symm.trans (h ▸ (digits_coords c d).2)

set_option maxHeartbeats 500000 in
private def residueIdealOf (K : Ideal (TruncatedWittVector p 2 R)) : Ideal R where
  carrier := {a | ∃ b, digits p a b ∈ K}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a c ⟨b, hb⟩ ⟨d, hd⟩
    obtain ⟨u, _, hu⟩ := add_digits_carry (⊤ : Ideal R)
      (a := a) (c := c) (by simp) (by simp) b d
    exact ⟨b + d + u, hu ▸ K.add_mem hb hd⟩
  smul_mem' := by
    rintro r a ⟨b, hb⟩
    refine ⟨r * b, ?_⟩
    change digits p (r * a) (r * b) ∈ K
    have h := K.mul_mem_left (digits p r 0) hb
    rwa [mul_digits, mul_zero, add_zero] at h

private def layerIdealOf (K : Ideal (TruncatedWittVector p 2 R)) : Ideal R where
  carrier := {b | layer p b ∈ K}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change layer p (a + b) ∈ K
    rw [layer_add]
    exact K.add_mem ha hb
  smul_mem' := by
    intro r a ha
    change layer p (r * a) ∈ K
    rw [← teich_mul_layer]
    exact K.mul_mem_left _ ha

private theorem residue_le_layer (K : Ideal (TruncatedWittVector p 2 R)) : residueIdealOf K ≤ layerIdealOf K := by
  rintro a ⟨b, hb⟩
  change layer p a ∈ K
  rw [← p_mul_digits a b]
  exact K.mul_mem_left _ hb

private theorem digits_sub (a b d : R) : (digits p a b : TruncatedWittVector p 2 R) - digits p a d = layer p (b - d) := by
  rw [layer_sub, digits, digits]
  abel

private theorem equal_coset (K : Ideal (TruncatedWittVector p 2 R)) {a b d : R} (hb : digits p a b ∈ K) (hd : digits p a d ∈ K) :
    Ideal.Quotient.mk (layerIdealOf K) b = Ideal.Quotient.mk (layerIdealOf K) d := by
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  change layer p (b - d) ∈ K
  rw [← digits_sub a b d]
  exact K.sub_mem hb hd

private def chosenDigit (K : Ideal (TruncatedWittVector p 2 R)) (a : residueIdealOf K) : R :=
  Classical.choose (show ∃ b, digits p (a : R) b ∈ K from a.property)

private theorem chosenDigit_mem (K : Ideal (TruncatedWittVector p 2 R)) (a : residueIdealOf K) :
    digits p (a : R) (chosenDigit K a) ∈ K :=
  Classical.choose_spec (show ∃ b, digits p (a : R) b ∈ K from a.property)

private def dataOf (K : Ideal (TruncatedWittVector p 2 R)) : IdealData R where
  residueIdeal := residueIdealOf K
  layerIdeal := layerIdealOf K
  le := residue_le_layer K
  secondDigit :=
    { toFun := fun a => Ideal.Quotient.mk (layerIdealOf K) (chosenDigit K a)
      map_add' := by
        intro a c
        let b := chosenDigit K a
        let d := chosenDigit K c
        obtain ⟨u, hu, h⟩ := add_digits_carry (residueIdealOf K) a.property c.property b d
        have hsum : digits p ((a : R) + (c : R)) (b + d + u) ∈ K :=
          h ▸ K.add_mem (chosenDigit_mem K a) (chosenDigit_mem K c)
        have hzero : Ideal.Quotient.mk (layerIdealOf K) u = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (residue_le_layer K hu)
        calc
          _ = Ideal.Quotient.mk (layerIdealOf K) (b + d + u) :=
            equal_coset K (chosenDigit_mem K (a + c)) hsum
          _ = _ := by simp only [map_add, hzero, add_zero, b, d]
      map_smul' := by
        intro r a
        let b := chosenDigit K a
        have hmul : digits p (r * (a : R)) (r * b) ∈ K := by
          have h := K.mul_mem_left (digits p r 0) (chosenDigit_mem K a)
          rwa [mul_digits, mul_zero, add_zero] at h
        calc
          _ = Ideal.Quotient.mk (layerIdealOf K) (r * b) :=
            equal_coset K (chosenDigit_mem K (r • a)) hmul
          _ = _ := by
            change Ideal.Quotient.mk (layerIdealOf K) (r * b) =
              r • Ideal.Quotient.mk (layerIdealOf K) b
            rw [map_mul, Algebra.smul_def]
            rfl }

private theorem represents_dataOf (K : Ideal (TruncatedWittVector p 2 R)) : Represents p (dataOf K) K := by
  intro a b
  constructor
  · intro h
    let ha : a ∈ residueIdealOf K := ⟨b, h⟩
    exact ⟨ha, equal_coset K h (chosenDigit_mem K ⟨a, ha⟩)⟩
  · rintro ⟨ha, hb⟩
    let a' : residueIdealOf K := ⟨a, ha⟩
    let c := chosenDigit K a'
    have he : Ideal.Quotient.mk (layerIdealOf K) b =
        Ideal.Quotient.mk (layerIdealOf K) c := hb
    have hd : layer p (b - c) ∈ K := by
      change b - c ∈ layerIdealOf K
      apply Ideal.Quotient.eq_zero_iff_mem.1
      rw [map_sub, he, sub_self]
    rw [← digits_sub a b c] at hd
    convert K.add_mem hd (chosenDigit_mem K a') using 1
    abel

private def idealOf (data : IdealData R) : Ideal (TruncatedWittVector p 2 R) where
  carrier := {x | ∃ a b : R, x = digits p a b ∧ ∃ ha : a ∈ data.residueIdeal,
    Ideal.Quotient.mk data.layerIdeal b = data.secondDigit ⟨a, ha⟩}
  zero_mem' := by
    refine ⟨0, 0, by simp, data.residueIdeal.zero_mem, ?_⟩
    change Ideal.Quotient.mk data.layerIdeal 0 = data.secondDigit 0
    simp
  add_mem' := by
    rintro x y ⟨a, b, rfl, ha, hb⟩ ⟨c, d, rfl, hc, hd⟩
    obtain ⟨u, hu, h⟩ := add_digits_carry data.residueIdeal ha hc b d
    have hu0 : Ideal.Quotient.mk data.layerIdeal u = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (data.le hu)
    refine ⟨a + c, b + d + u, h, data.residueIdeal.add_mem ha hc, ?_⟩
    rw [map_add, map_add, hb, hd, hu0, add_zero]
    exact (data.secondDigit.map_add ⟨a, ha⟩ ⟨c, hc⟩).symm
  smul_mem' := by
    rintro x y ⟨a, b, rfl, ha, hb⟩
    obtain ⟨r, s, hr⟩ := digits_surj x
    rw [← hr]
    change ∃ c d : R, digits p r s * digits p a b = (digits p c d : TruncatedWittVector p 2 R) ∧ ∃ hc : c ∈ data.residueIdeal,
      Ideal.Quotient.mk data.layerIdeal d = data.secondDigit ⟨c, hc⟩
    have hzero : Ideal.Quotient.mk data.layerIdeal (a * s) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (data.layerIdeal.mul_mem_right s (data.le ha))
    refine ⟨r * a, r * b + a * s, mul_digits r s a b, data.residueIdeal.mul_mem_left r ha, ?_⟩
    rw [map_add, hzero, add_zero, map_mul, hb]
    exact (data.secondDigit.map_smul r (⟨a, ha⟩ : data.residueIdeal)).symm

private theorem represents_idealOf (data : IdealData R) : Represents p data (idealOf data) := by
  intro a b
  constructor
  · rintro ⟨c, d, h, hc, hd⟩
    obtain ⟨rfl, rfl⟩ := digits_inj h
    exact ⟨hc, hd⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, b, rfl, ha, hb⟩

private theorem ideal_unique {data : IdealData R} {K K' : Ideal (TruncatedWittVector p 2 R)}
    (h : Represents p data K) (h' : Represents p data K') : K = K' := by
  ext x
  obtain ⟨a, b, rfl⟩ := digits_surj x
  exact (h a b).trans (h' a b).symm

private theorem residue_eq {data : IdealData R} {K : Ideal (TruncatedWittVector p 2 R)}
    (h : Represents p data K) : residueIdealOf K = data.residueIdeal := by
  ext a
  constructor
  · rintro ⟨b, hb⟩
    exact ((h a b).1 hb).choose
  · intro ha
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (data.secondDigit ⟨a, ha⟩)
    exact ⟨b, (h a b).2 ⟨ha, hb⟩⟩

private theorem layer_eq {data : IdealData R} {K : Ideal (TruncatedWittVector p 2 R)}
    (h : Represents p data K) : layerIdealOf K = data.layerIdeal := by
  ext b
  change layer p b ∈ K ↔ b ∈ data.layerIdeal
  rw [← digits_zero_left, h 0 b]
  constructor
  · rintro ⟨hb, h0⟩
    apply Ideal.Quotient.eq_zero_iff_mem.1
    change Ideal.Quotient.mk data.layerIdeal b = data.secondDigit 0 at h0
    simpa only [map_zero] using h0
  · intro h0
    refine ⟨data.residueIdeal.zero_mem, ?_⟩
    change Ideal.Quotient.mk data.layerIdeal b = data.secondDigit 0
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.2 h0

private theorem data_unique {data data' : IdealData R} {K : Ideal (TruncatedWittVector p 2 R)}
    (h : Represents p data K) (h' : Represents p data' K) : data = data' := by
  have hi := (residue_eq h).symm.trans (residue_eq h')
  have hj := (layer_eq h).symm.trans (layer_eq h')
  cases data with
  | mk I J e f =>
    cases data' with
    | mk I' J' e' f' =>
      dsimp only at hi hj
      subst I'
      subst J'
      have hf : f = f' := by
        ext a
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (f a)
        have hbK := (h a b).2 ⟨a.property, hb⟩
        obtain ⟨ha, hb'⟩ := (h' a b).1 hbK
        exact hb.symm.trans hb'
      subst f'
      rfl

private theorem classification : Classifies p R :=
  ⟨fun K => ⟨dataOf K, represents_dataOf K, fun data h =>
    data_unique h (represents_dataOf K)⟩, fun data =>
    ⟨idealOf data, represents_idealOf data, fun K h => ideal_unique h (represents_idealOf data)⟩⟩

private theorem perfect_valuationSubring {F Γ : Type*} [Field F] [CharP F p]
    [PerfectRing F p] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) :
    PerfectRing v.valuationSubring p := by
  constructor
  constructor
  · intro x y h
    apply v.valuationSubring.subtype_injective
    apply (frobeniusEquiv F p).injective
    exact congrArg (fun z : v.valuationSubring => (z : F)) h
  · intro x
    obtain ⟨y, hy⟩ := (frobeniusEquiv F p).surjective (x : F)
    change y ^ p = (x : F) at hy
    have hv : v y ^ p ≤ (1 : Γ) ^ p := by
      rw [← map_pow, hy, one_pow]
      exact x.property
    have hmem : y ∈ v.valuationSubring := by
      rw [Valuation.mem_valuationSubring_iff]
      exact (pow_le_pow_iff_left₀ zero_le zero_le (Fact.out : p.Prime).ne_zero).1 hv
    refine ⟨⟨y, hmem⟩, ?_⟩
    apply v.valuationSubring.subtype_injective
    exact hy

end

end OMA.S_mo_460080

open OMA.S_mo_460080 in
theorem OMA.solution : type_of% @OMA.S_mo_460080.main := by
  intro p _
  constructor
  · intro R _ _ _ _ _
    exact classification
  · intro F _ _ _ Γ _ v
    let : CharP v.valuationSubring p :=
      ⟨fun n => by
        rw [← CharP.cast_eq_zero_iff F p n, ← map_natCast v.valuationSubring.subtype,
          map_eq_zero_iff _ v.valuationSubring.subtype_injective]⟩
    let : PerfectRing v.valuationSubring p := perfect_valuationSubring v
    exact classification
