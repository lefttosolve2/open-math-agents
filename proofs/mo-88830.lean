import OMAStatements.S_mo_88830
import Mathlib

/-!
Part 1: the map y ↦ y^p - y is additive with kernel K of size at most p (roots of X^p - X);
its image lies in the kernel Z of the trace (telescoping, y^q = y), and Z has at most p^(r-1)
elements (roots of the trace polynomial). Counting the fibres, |image| * |K| = p^r, which forces
|K| = p and image = Z; so each fibre has p elements when the trace vanishes, none otherwise.
Part 2: apply part 1 with f = 0 and count the squares: (q+1)/2 of them for odd q.
Part 3: the coefficients are given by a strong recursion, and the recursion forces uniqueness.
Part 4: with W = (1-X)(1-qX), the derivative of W^p Z^2 vanishes (geometric series identities),
and its constant coefficient is 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_88830.main := by
  classical
  have h1 : ∀ (p r : ℕ) (F : Type) [Field F] [Fintype F] [CharP F p],
      Nat.Prime p → Fintype.card F = p ^ r →
      ∀ (f : Polynomial F) (S : Set F),
        OMA.S_mo_88830.pointCount p f S =
          p * Nat.card {x : F // x ∈ S ∧ OMA.S_mo_88830.absoluteTrace p r (f.eval x) = 0} := by
    intro p r F _ _ _ hp hq f S
    have hfact : Fact p.Prime := ⟨hp⟩
    have hp1 : 1 < p := hp.one_lt
    have hr : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · have := Fintype.one_lt_card (α := F)
        rw [hq, h] at this
        simp at this
      · exact h
    have hTrphi : ∀ y : F, ∑ i ∈ Finset.range r, (y ^ p - y) ^ (p ^ i) = 0 := by
      intro y
      have h : ∀ i, (y ^ p - y) ^ (p ^ i) = y ^ (p ^ (i + 1)) - y ^ (p ^ i) := by
        intro i
        rw [sub_pow_char_pow, ← pow_mul, ← pow_succ']
      simp only [h]
      have key := Finset.sum_range_sub (fun i => y ^ (p ^ i)) r
      beta_reduce at key
      rw [key, pow_zero, pow_one, ← hq, FiniteField.pow_card, sub_self]
    obtain ⟨K, hK⟩ : ∃ K : Finset F, K = Finset.univ.filter (fun y : F => y ^ p - y = 0) :=
      ⟨_, rfl⟩
    have hfib : ∀ a y0 : F, y0 ^ p - y0 = a →
        (Finset.univ.filter (fun y : F => y ^ p - y = a)).card = K.card := by
      intro a y0 hy0
      rw [hK]
      apply Finset.card_equiv (Equiv.subRight y0)
      intro y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply]
      rw [sub_pow_char, ← hy0]
      constructor <;> intro h <;> linear_combination h
    obtain ⟨I, hI⟩ : ∃ I : Finset F, I = Finset.univ.image (fun y : F => y ^ p - y) := ⟨_, rfl⟩
    have hcount : p ^ r = I.card * K.card := by
      rw [← hq, ← Finset.card_univ,
        Finset.card_eq_sum_card_image (fun y : F => y ^ p - y) Finset.univ, ← hI]
      apply Finset.sum_const_nat
      intro a ha
      rw [hI, Finset.mem_image] at ha
      obtain ⟨y0, _, hy0⟩ := ha
      exact hfib a y0 hy0
    have hKle : K.card ≤ p := by
      have hne := FiniteField.X_pow_card_sub_X_ne_zero F hp1
      calc K.card ≤ (Polynomial.X ^ p - Polynomial.X : Polynomial F).natDegree := by
            apply Polynomial.card_le_degree_of_subset_roots
            intro y hy
            rw [Finset.mem_val, hK, Finset.mem_filter] at hy
            rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
              Polynomial.eval_pow, Polynomial.eval_X]
            exact hy.2
        _ = p := FiniteField.X_pow_card_sub_X_natDegree_eq F hp1
    obtain ⟨T, hT⟩ : ∃ T : Polynomial F, T = ∑ i ∈ Finset.range r, Polynomial.X ^ (p ^ i) :=
      ⟨_, rfl⟩
    have hTeval : ∀ a : F, T.eval a = ∑ i ∈ Finset.range r, a ^ (p ^ i) := by
      intro a
      rw [hT, Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
    have hTdeg : T.natDegree ≤ p ^ (r - 1) := by
      rw [hT]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i hi
      rw [Polynomial.natDegree_X_pow]
      rw [Finset.mem_range] at hi
      exact Nat.pow_le_pow_right hp.pos (by omega)
    have hT0 : T ≠ 0 := by
      intro h
      have hc := congrArg (fun P : Polynomial F => P.coeff (p ^ (r - 1))) h
      simp only [hT, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single (r - 1)] at hc
      · simp at hc
      · intro b _ hb
        rw [if_neg]
        intro hb'
        exact hb (Nat.pow_right_injective hp.two_le hb').symm
      · intro h'
        exact absurd (Finset.mem_range.mpr (by omega)) h'
    obtain ⟨Z, hZ⟩ : ∃ Z : Finset F,
        Z = Finset.univ.filter (fun a : F => ∑ i ∈ Finset.range r, a ^ (p ^ i) = 0) := ⟨_, rfl⟩
    have hZle : Z.card ≤ p ^ (r - 1) := by
      refine le_trans ?_ hTdeg
      apply Polynomial.card_le_degree_of_subset_roots
      intro a ha
      rw [Finset.mem_val, hZ, Finset.mem_filter] at ha
      rw [Polynomial.mem_roots hT0, Polynomial.IsRoot.def, hTeval]
      exact ha.2
    have hIZ : I ⊆ Z := by
      intro a ha
      rw [hI, Finset.mem_image] at ha
      obtain ⟨y, _, rfl⟩ := ha
      rw [hZ, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hTrphi y⟩
    have hpr : p ^ r = p * p ^ (r - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hKp : K.card = p ∧ I.card = Z.card := by
      have hIle := Finset.card_le_card hIZ
      have hP : 0 < p ^ (r - 1) := pow_pos hp.pos _
      have hkp : K.card = p := by
        by_contra hne
        have hlt : K.card + 1 ≤ p := by omega
        have e1 : I.card * K.card ≤ p ^ (r - 1) * K.card :=
          Nat.mul_le_mul_right _ (hIle.trans hZle)
        have e2 : p ^ (r - 1) * (K.card + 1) ≤ p ^ (r - 1) * p := Nat.mul_le_mul_left _ hlt
        nlinarith
      refine ⟨hkp, ?_⟩
      have e3 : p * p ^ (r - 1) = p * I.card := by rw [← hpr, hcount, hkp, mul_comm]
      have e4 := Nat.eq_of_mul_eq_mul_left hp.pos e3
      exact le_antisymm hIle (hZle.trans e4.le)
    have hkey : ∀ a : F, (Finset.univ.filter (fun y : F => y ^ p - y = a)).card =
        if ∑ i ∈ Finset.range r, a ^ (p ^ i) = 0 then p else 0 := by
      intro a
      split_ifs with ha
      · have haZ : a ∈ Z := by
          rw [hZ, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, ha⟩
        rw [← Finset.eq_of_subset_of_card_le hIZ hKp.2.ge, hI, Finset.mem_image] at haZ
        obtain ⟨y0, _, hy0⟩ := haZ
        rw [hfib a y0 hy0]
        exact hKp.1
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ hy
        apply ha
        rw [← hy]
        exact hTrphi y
    unfold OMA.S_mo_88830.pointCount OMA.S_mo_88830.absoluteTrace
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype, Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ S
    · simp only [hx, true_and]
      rw [← Finset.card_filter, hkey]
      split_ifs <;> simp
    · simp [hx]
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro p r F _ _ _ hp hp2 hq
    rw [h1 p r F hp hq]
    congr 1
    have htr : ∀ x : F,
        OMA.S_mo_88830.absoluteTrace p r ((0 : Polynomial F).eval x) = 0 := by
      intro x
      simp only [Polynomial.eval_zero, OMA.S_mo_88830.absoluteTrace]
      apply Finset.sum_eq_zero
      intro i _
      exact zero_pow (pow_ne_zero _ hp.ne_zero)
    simp only [htr, and_true]
    have hs : (Finset.univ.filter (fun x : F => x ∈ Set.range fun x : F => x ^ 2)) =
        Finset.univ.image (fun x : F => x ^ 2) := by
      ext a
      simp [Set.mem_range]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hq, hs]
    have hfib2 : ∀ a ∈ Finset.univ.image (fun x : F => x ^ 2), a ≠ 0 →
        (Finset.univ.filter (fun x : F => x ^ 2 = a)).card = 2 := by
      intro a ha ha0
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha
      obtain ⟨b, rfl⟩ := ha
      have hb : b ≠ 0 := by
        rintro rfl
        simp at ha0
      have hbb : b ≠ -b := by
        intro h
        have h2 : (2 : F) * b = 0 := by linear_combination h
        rcases mul_eq_zero.mp h2 with h3 | h3
        · have : ((2 : ℕ) : F) = 0 := by exact_mod_cast h3
          rw [CharP.cast_eq_zero_iff F p 2] at this
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
        · exact hb h3
      rw [show (Finset.univ.filter (fun x : F => x ^ 2 = b ^ 2)) = {b, -b} by
        ext x
        simp [sq_eq_sq_iff_eq_or_eq_neg]]
      exact Finset.card_pair hbb
    have hcnt := Finset.card_eq_sum_card_image (fun x : F => x ^ 2) Finset.univ
    simp only [Finset.card_univ] at hcnt
    have h0mem : (0 : F) ∈ Finset.univ.image (fun x : F => x ^ 2) :=
      Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    rw [← Finset.add_sum_erase _ _ h0mem] at hcnt
    have hsum : ∑ b ∈ (Finset.univ.image (fun x : F => x ^ 2)).erase 0,
        (Finset.univ.filter (fun x : F => x ^ 2 = b)).card =
        ∑ b ∈ (Finset.univ.image (fun x : F => x ^ 2)).erase 0, 2 :=
      Finset.sum_congr rfl (fun b hb =>
        hfib2 b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb))
    have hz : (Finset.univ.filter (fun x : F => x ^ 2 = 0)).card = 1 := by
      rw [show (Finset.univ.filter (fun x : F => x ^ 2 = 0)) = {0} by
        ext x
        simp, Finset.card_singleton]
    rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0mem, hz] at hcnt
    have hpos : 0 < (Finset.univ.image (fun x : F => x ^ 2)).card :=
      Finset.card_pos.mpr ⟨0, h0mem⟩
    omega
  · intro N
    obtain ⟨z, hz⟩ : ∃ z : ℕ → ℚ, z = fun n => Nat.strongRec (motive := fun _ => ℚ)
        (fun n ih => if n = 0 then 1 else
          (∑ i : Fin n, (N i : ℚ) * ih (n - 1 - i) (by have := i.isLt; omega)) / n) n :=
      ⟨_, rfl⟩
    have hz' : ∀ n, z n = if n = 0 then 1 else (∑ i : Fin n, (N i : ℚ) * z (n - 1 - i)) / n := by
      intro n
      rw [hz]
      dsimp only
      rw [Nat.strongRec_eq]
    have hz0 : z 0 = 1 := by rw [hz' 0, if_pos rfl]
    have hzs : ∀ n : ℕ, z (n + 1) * ((n + 1 : ℕ) : ℚ) =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (N ij.1 : ℚ) * z ij.2 := by
      intro n
      have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [hz' (n + 1), if_neg (Nat.add_one_ne_zero n), div_mul_cancel₀ _ hne,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Nat.add_sub_cancel]
      exact Fin.sum_univ_eq_sum_range (fun i => (N i : ℚ) * z (n - i)) (n + 1)
    have hZ : OMA.S_mo_88830.IsZeta N (PowerSeries.mk z) := by
      unfold OMA.S_mo_88830.IsZeta
      refine ⟨?_, ?_⟩
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, hz0]
      · ext n
        simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
        exact_mod_cast hzs n
    have huniq : ∀ A B : PowerSeries ℚ, OMA.S_mo_88830.IsZeta N A →
        OMA.S_mo_88830.IsZeta N B → A = B := by
      intro A B hA hB
      unfold OMA.S_mo_88830.IsZeta at hA hB
      ext n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rcases n with _ | n
        · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
            PowerSeries.coeff_zero_eq_constantCoeff_apply, hA.1, hB.1]
        · have eA := congrArg (PowerSeries.coeff n) hA.2
          have eB := congrArg (PowerSeries.coeff n) hB.2
          rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at eA eB
          have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
              PowerSeries.coeff x.1 (PowerSeries.mk fun j => (N j : ℚ)) * PowerSeries.coeff x.2 A =
              ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
              PowerSeries.coeff x.1 (PowerSeries.mk fun j => (N j : ℚ)) * PowerSeries.coeff x.2 B := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [ih x.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega)]
          have hne : (n : ℚ) + 1 ≠ 0 := by positivity
          exact mul_right_cancel₀ hne (eA.trans (hsum.trans eB.symm))
    exact ⟨PowerSeries.mk z, hZ, fun W hW => huniq W _ hW hZ⟩
  · intro p r hp hp2 Z hZ
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    simp only [OMA.S_mo_88830.IsZeta] at hZ
    obtain ⟨hZ0, hZd⟩ := hZ
    have hgeo : ∀ c : ℚ,
        (1 - PowerSeries.C c * PowerSeries.X) * PowerSeries.mk (fun n => c ^ n) = 1 := by
      intro c
      ext n
      rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul]
      rcases n with _ | n
      · simp
      · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
          PowerSeries.coeff_one, if_neg (Nat.add_one_ne_zero n)]
        ring
    have hodd : Odd ((m + 1) ^ r) := (hp.odd_of_ne_two hp2).pow
    have hZd' : PowerSeries.C (2 : ℚ) * PowerSeries.derivative ℚ Z =
        PowerSeries.C ((m : ℚ) + 1) *
          (PowerSeries.C ((((m + 1) ^ r : ℕ)) : ℚ) *
            PowerSeries.mk (fun n => ((((m + 1) ^ r : ℕ)) : ℚ) ^ n) +
            PowerSeries.mk (fun n => (1 : ℚ) ^ n)) * Z := by
      rw [hZd, ← mul_assoc]
      congr 1
      ext j
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      obtain ⟨k, hk⟩ := (hodd.pow : Odd (((m + 1) ^ r) ^ (j + 1))).add_one
      rw [hk, show (k + k) / 2 = k by omega]
      have hkQ : ((((m + 1) ^ r : ℕ)) : ℚ) ^ (j + 1) + 1 = (k : ℚ) + k := by exact_mod_cast hk
      push_cast at hkQ ⊢
      linear_combination (-((m : ℚ) + 1)) * hkQ
    have hC2 : PowerSeries.C (2 : ℚ) = 2 := map_ofNat _ 2
    have hCm : PowerSeries.C ((m : ℚ) + 1) = (m : PowerSeries ℚ) + 1 := by
      rw [map_add, map_one, map_natCast]
    rw [hC2, hCm] at hZd'
    have hq := hgeo ((((m + 1) ^ r : ℕ)) : ℚ)
    have h1g := hgeo 1
    rw [map_one, one_mul] at h1g
    apply PowerSeries.derivative.ext
    · rw [sq Z]
      simp only [Derivation.leibniz, PowerSeries.derivative_pow, Nat.add_sub_cancel, map_sub,
        Derivation.map_one_eq_zero, PowerSeries.derivative_X, PowerSeries.derivative_C,
        smul_eq_mul, Nat.cast_add, Nat.cast_one]
      linear_combination
        (((1 - PowerSeries.X : PowerSeries ℚ) *
          (1 - PowerSeries.C ((((m + 1) ^ r : ℕ)) : ℚ) * PowerSeries.X)) ^ (m + 1) * Z) * hZd' +
        (((1 - PowerSeries.X : PowerSeries ℚ) *
          (1 - PowerSeries.C ((((m + 1) ^ r : ℕ)) : ℚ) * PowerSeries.X)) ^ m * Z ^ 2 *
          ((m : PowerSeries ℚ) + 1) * (1 - PowerSeries.X) *
          PowerSeries.C ((((m + 1) ^ r : ℕ)) : ℚ)) * hq +
        (((1 - PowerSeries.X : PowerSeries ℚ) *
          (1 - PowerSeries.C ((((m + 1) ^ r : ℕ)) : ℚ) * PowerSeries.X)) ^ m * Z ^ 2 *
          ((m : PowerSeries ℚ) + 1) *
          (1 - PowerSeries.C ((((m + 1) ^ r : ℕ)) : ℚ) * PowerSeries.X)) * h1g
    · simp [hZ0]
