import OMAStatements.S_mo_61300
import Mathlib
-- Credit: @pankajarm

namespace OMA.X178w5B
open OMA.S_mo_61300

lemma sumNat_eq : ∀ {n : ℕ} (f : Fin n → ℕ), sumNat f = ∑ i, f i
  | 0, f => by simp [sumNat]
  | n + 1, f => by rw [sumNat, Fin.sum_univ_succ, sumNat_eq]; rfl

lemma sumFin_eq {R : Type} [AddCommMonoid R] : ∀ {n : ℕ} (f : Fin n → R), sumFin f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | n + 1, f => by rw [sumFin, Fin.sum_univ_succ, sumFin_eq]; rfl

lemma powRed {R : Type} [CommRing R] (p : ℕ) (hred : ∀ x : R, x ^ p = 0 → x = 0) :
    ∀ (e : ℕ) (x : R), x ^ (p ^ e) = 0 → x = 0
  | 0, x, h => by simpa using h
  | e + 1, x, h => by
    apply powRed p hred e
    apply hred
    rw [← pow_mul, ← pow_succ]; exact h

theorem part1 (R : Type) [CommRing R] (d p e m Δ : ℕ) (hp : 2 ≤ p) (hΔ : Δ < p ^ e)
    (hred : ∀ x : R, x ^ p = 0 → x = 0) (ξ : (Fin (d + 1) → ℕ) → R)
    (hξ : IsTopCechClass d m ξ) :
    IsTopCechClass d (p ^ e * m - Δ) (frobShiftTopCech d p e Δ ξ) ∧
      ((∀ b, frobShiftTopCech d p e Δ ξ b = 0) → ∀ a, ξ a = 0) := by
  have hq : 0 < p ^ e := by positivity
  constructor
  · intro b hb
    unfold frobShiftTopCech
    simp only
    split_ifs with hc
    · set a : Fin (d + 1) → ℕ := fun i =>
        if i.val = 0 then (b ⟨0, Nat.zero_lt_succ d⟩ + Δ) / p ^ e else b i / p ^ e with ha_def
      by_cases ha : IsNegBasis d m a
      · exfalso; apply hb
        obtain ⟨h1, h2⟩ := ha
        have k0 : b 0 + Δ = p ^ e * a 0 := by
          simp only [ha_def]; simp
          exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hc.1)).symm
        have ks : ∀ j : Fin d, b j.succ = p ^ e * a j.succ := by
          intro j; simp only [ha_def]; simp
          exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hc.2 j))).symm
        constructor
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · have := Nat.mul_le_mul_left (p ^ e) (h1 0); omega
          · have := Nat.mul_le_mul_left (p ^ e) (h1 j.succ); rw [ks j]; omega
        · rw [sumNat_eq] at h2 ⊢
          rw [Fin.sum_univ_succ] at h2 ⊢
          have : ∑ j : Fin d, b j.succ = p ^ e * ∑ j : Fin d, a j.succ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => ks j)
          rw [this, ← h2, mul_add]; omega
      · rw [hξ a ha, zero_pow (by omega)]
    · rfl
  · intro hall a
    by_cases ha : IsNegBasis d m a
    · have h0 := ha.1 0
      set b : Fin (d + 1) → ℕ := fun i => if i.val = 0 then p ^ e * a i - Δ else p ^ e * a i
        with hb_def
      have hge := Nat.mul_le_mul_left (p ^ e) h0
      have b0 : b ⟨0, Nat.zero_lt_succ d⟩ + Δ = p ^ e * a 0 := by
        simp only [hb_def]; simp; omega
      have bs : ∀ j : Fin d, b j.succ = p ^ e * a j.succ := by
        intro j; simp [hb_def]
      have := hall b
      unfold frobShiftTopCech at this
      simp only at this
      rw [if_pos ⟨by rw [b0]; simp, fun j => by rw [bs j]; simp⟩] at this
      have hfun : (fun i : Fin (d + 1) =>
          if i.val = 0 then (b ⟨0, Nat.zero_lt_succ d⟩ + Δ) / p ^ e else b i / p ^ e) = a := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.val_zero, if_true]
          rw [b0, Nat.mul_div_cancel_left _ hq]
        · simp only [Fin.val_succ, Nat.succ_ne_zero, if_false]
          rw [bs j, Nat.mul_div_cancel_left _ hq]
      rw [hfun] at this
      exact powRed p hred e _ this
    · exact hξ a ha


lemma trip_eta (a : Fin 3 → ℕ) : a = tripleNat (a 0) (a 1) (a 2) := by
  funext i; fin_cases i <;> rfl

lemma negb3 (m : ℕ) (a : Fin 3 → ℕ) :
    IsNegBasis 2 m a ↔ (1 ≤ a 0 ∧ 1 ≤ a 1 ∧ 1 ≤ a 2 ∧ a 0 + a 1 + a 2 = m) := by
  unfold IsNegBasis
  rw [sumNat_eq, Fin.sum_univ_three, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  tauto

lemma fq_eval0 {R : Type} [CommRing R] (m : ℕ) (ξ : (Fin 3 → ℕ) → R) (x y z : ℕ)
    (hx : 3 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hs : x + y + z = m + 5) :
    frobFermatQuintic m ξ (tripleNat (2 * x - 5) (2 * y) (2 * z)) = ξ (tripleNat x y z) ^ 2 := by
  unfold frobFermatQuintic
  simp only [tripleNat]
  simp
  rw [if_pos (by omega), if_pos (by omega)]
  have : (2 * x - 5 + 5) / 2 = x := by omega
  rw [this]

lemma fq_eval1 {R : Type} [CommRing R] (m : ℕ) (ξ : (Fin 3 → ℕ) → R) (x y z : ℕ)
    (hx : 1 ≤ x) (hy : 3 ≤ y) (hz : 1 ≤ z) (hs : x + y + z = m + 5) :
    frobFermatQuintic m ξ (tripleNat (2 * x) (2 * y - 5) (2 * z)) = ξ (tripleNat x y z) ^ 2 := by
  unfold frobFermatQuintic
  simp only [tripleNat]
  simp
  rw [if_pos (by omega), if_pos (by omega)]
  have : (2 * y - 5 + 5) / 2 = y := by omega
  rw [this]

lemma fq_eval2 {R : Type} [CommRing R] (m : ℕ) (ξ : (Fin 3 → ℕ) → R) (x y z : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 3 ≤ z) (hs : x + y + z = m + 5) :
    frobFermatQuintic m ξ (tripleNat (2 * x) (2 * y) (2 * z - 5)) = ξ (tripleNat x y z) ^ 2 := by
  unfold frobFermatQuintic
  simp only [tripleNat]
  simp
  rw [if_pos (by omega), if_pos (by omega)]
  have : (2 * z - 5 + 5) / 2 = z := by omega
  rw [this]

lemma fq_kill {R : Type} [CommRing R] (hred : ∀ x : R, x ^ 2 = 0 → x = 0) (m : ℕ)
    (ξ : (Fin 3 → ℕ) → R) (hF : ∀ b, frobFermatQuintic m ξ b = 0) (a : Fin 3 → ℕ)
    (h1 : 1 ≤ a 0 ∧ 1 ≤ a 1 ∧ 1 ≤ a 2 ∧ a 0 + a 1 + a 2 = m + 5)
    (h3 : 3 ≤ a 0 ∨ 3 ≤ a 1 ∨ 3 ≤ a 2) : ξ a = 0 := by
  rw [trip_eta a]
  apply hred
  obtain ⟨g0, g1, g2, gs⟩ := h1
  rcases h3 with h | h | h
  · rw [← fq_eval0 m ξ _ _ _ h g1 g2 gs]; exact hF _
  · rw [← fq_eval1 m ξ _ _ _ g0 h g2 gs]; exact hF _
  · rw [← fq_eval2 m ξ _ _ _ g0 g1 h gs]; exact hF _

lemma fq_zero {R : Type} [CommRing R] (m : ℕ) (ξ : (Fin 3 → ℕ) → R)
    (h : ∀ x y z, (3 ≤ x ∨ 3 ≤ y ∨ 3 ≤ z) → ξ (tripleNat x y z) = 0) (b : Fin 3 → ℕ) :
    frobFermatQuintic m ξ b = 0 := by
  unfold frobFermatQuintic
  apply ite_eq_right_iff.mpr
  intro H
  have e0 : ∀ y z, ξ (tripleNat ((b ⟨0, by decide⟩ + 5) / 2) y z) = 0 :=
    fun y z => h _ _ _ (Or.inl (by omega))
  have e1 : ∀ x z, ξ (tripleNat x ((b ⟨1, by decide⟩ + 5) / 2) z) = 0 :=
    fun x z => h _ _ _ (Or.inr (Or.inl (by omega)))
  have e2 : ∀ x y, ξ (tripleNat x y ((b ⟨2, by decide⟩ + 5) / 2)) = 0 :=
    fun x y => h _ _ _ (Or.inr (Or.inr (by omega)))
  simp only [e0, e1, e2]
  simp

theorem part2 (R : Type) [CommRing R] (h2 : (2 : R) = 0) (h01 : (1 : R) ≠ 0)
    (hred : ∀ x : R, x ^ 2 = 0 → x = 0) :
      (∀ x y z : R, 5 * x ^ 4 = 0 → 5 * y ^ 4 = 0 → 5 * z ^ 4 = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧
      (∃ ξ0 : (Fin 3 → Nat) → R,
        IsTopCechClass 2 6 ξ0 ∧
        (∃ a, ξ0 a ≠ 0) ∧
        (∀ b, frobFermatQuintic 1 ξ0 b = 0) ∧
        (∀ ξ : (Fin 3 → Nat) → R, IsTopCechClass 2 6 ξ →
          ((∀ b, frobFermatQuintic 1 ξ b = 0) ↔
            ∃ c : R, ∀ a, ξ a = c * ξ0 a))) ∧
      (∀ m : Nat, 2 ≤ m → ∀ ξ : (Fin 3 → Nat) → R, IsTopCechClass 2 (m + 5) ξ →
        (∀ b, frobFermatQuintic m ξ b = 0) → ∀ a, ξ a = 0) := by
  have h5 : (5 : R) = 1 := by
    have : (5 : R) = 2 * 2 + 1 := by norm_num
    rw [this, h2]; ring
  have r4 : ∀ x : R, 5 * x ^ 4 = 0 → x = 0 := by
    intro x hx
    rw [h5, one_mul] at hx
    apply hred; apply hred
    rw [← pow_mul]; exact hx
  refine ⟨fun x y z hx hy hz => ⟨r4 x hx, r4 y hy, r4 z hz⟩, ?_, ?_⟩
  · classical
    let ξ0 : (Fin 3 → ℕ) → R := fun a => if a = tripleNat 2 2 2 then 1 else 0
    have z0 : ∀ x y z, (3 ≤ x ∨ 3 ≤ y ∨ 3 ≤ z) → ξ0 (tripleNat x y z) = 0 := by
      intro x y z h
      simp only [ξ0]
      rw [if_neg]
      intro e
      have e0 := congrFun e 0
      have e1 := congrFun e 1
      have e2 := congrFun e 2
      simp [tripleNat] at e0 e1 e2
      omega
    refine ⟨ξ0, ?_, ⟨tripleNat 2 2 2, by simp [ξ0, h01]⟩, fq_zero 1 ξ0 z0, ?_⟩
    · intro a ha
      simp only [ξ0]
      rw [if_neg]
      rintro rfl
      apply ha
      rw [negb3]
      simp [tripleNat]
    · intro ξ hξ
      constructor
      · intro hF
        refine ⟨ξ (tripleNat 2 2 2), fun a => ?_⟩
        by_cases e : a = tripleNat 2 2 2
        · subst e; simp [ξ0]
        · simp only [ξ0, if_neg e, mul_zero]
          by_cases hb : IsNegBasis 2 6 a
          · rw [negb3] at hb
            apply fq_kill hred 1 ξ hF a hb
            by_contra hc
            apply e
            rw [trip_eta a]
            have : a 0 = 2 := by omega
            have : a 1 = 2 := by omega
            have : a 2 = 2 := by omega
            simp [*]
          · exact hξ a hb
      · rintro ⟨c, hc⟩
        apply fq_zero
        intro x y z h
        rw [hc, z0 x y z h, mul_zero]
  · intro m hm ξ hξ hF a
    by_cases hb : IsNegBasis 2 (m + 5) a
    · rw [negb3] at hb
      exact fq_kill hred m ξ hF a hb (by omega)
    · exact hξ a hb

lemma cubic_b (b : Fin 3 → ℕ) (h : 1 ≤ b 0 ∧ 1 ≤ b 1 ∧ 1 ≤ b 2 ∧ b 0 + b 1 + b 2 = 3) :
    b = tripleNat 1 1 1 := by
  rw [trip_eta b]
  have : b 0 = 1 := by omega
  have : b 1 = 1 := by omega
  have : b 2 = 1 := by omega
  simp [*]

theorem part3 (R : Type) [CommRing R] (hred : ∀ x : R, x ^ 2 = 0 → x = 0) :
      (∀ ξ : (Fin 3 → Nat) → R, IsTopCechClass 2 3 ξ →
        ∀ b, frobPlaneCubic (1 : R) 1 1 0 ξ b = 0) ∧
      (∀ ξ : (Fin 3 → Nat) → R, IsTopCechClass 2 3 ξ →
        (∀ b, frobPlaneCubic (1 : R) 1 1 1 ξ b = 0) → ∀ a, ξ a = 0) := by
  constructor
  · intro ξ _ b
    unfold frobPlaneCubic
    simp only
    split_ifs <;> first | omega | simp
  · intro ξ hξ hF a
    by_cases hb : IsNegBasis 2 3 a
    · rw [negb3] at hb
      rw [cubic_b a hb]
      apply hred
      have := hF (tripleNat 1 1 1)
      unfold frobPlaneCubic at this
      simpa [tripleNat] using this
    · exact hξ a hb


theorem iter_mono (V : Nat → Type) (z : ∀ k, V k) (F : ∀ k, V k → V (k + 1))
    (hz : ∀ k, F k (z k) = z (k + 1)) (e1 : ℕ) (x : V 0) (h : iterMap V F e1 x = z e1) :
    ∀ e2 : ℕ, e1 ≤ e2 → iterMap V F e2 x = z e2 := by
  intro e2 he
  induction e2 with
  | zero =>
    have : e1 = 0 := by omega
    subst this; exact h
  | succ e ih =>
    rcases Nat.lt_or_ge e1 (e + 1) with hl | hl
    · rw [iterMap, ih (by omega), hz]
    · have : e1 = e + 1 := by omega
      subst this; exact h

theorem dual_id (R : Type) [CommRing R] (n m : Nat) (M : Fin m → Fin n → R) (φ : R → R)
    (η : Fin m → R) (ξ : Fin n → R) :
    sumFin (fun i => η i * semilinearFrob M φ ξ i) =
      sumFin (fun j => cartierTrace M η j * φ (ξ j)) := by
  simp only [semilinearFrob, cartierTrace, sumFin_eq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_)); ring

theorem inj_of_surj (R : Type) [CommRing R] (n m : Nat) (M : Fin m → Fin n → R) (φ : R → R)
    (hφ : ∀ x : R, φ x = 0 → x = 0)
    (hs : ∀ w : Fin n → R, ∃ η : Fin m → R, cartierTrace M η = w)
    (ξ : Fin n → R) (hF : ∀ i, semilinearFrob M φ ξ i = 0) (j : Fin n) : ξ j = 0 := by
  classical
  obtain ⟨η, hη⟩ := hs (fun j' => if j' = j then 1 else 0)
  have := dual_id R n m M φ η ξ
  simp only [hF, mul_zero, hη, sumFin_eq] at this
  simp at this
  exact hφ _ this.symm

theorem part4 :
    ((∀ (V : Nat → Type) (z : ∀ k, V k) (F : ∀ k, V k → V (k + 1)),
        (∀ k, F k (z k) = z (k + 1)) →
        ∀ e1 e2 : Nat, e1 ≤ e2 → ∀ x : V 0,
          iterMap V F e1 x = z e1 → iterMap V F e2 x = z e2) ∧
      (∀ (R : Type) [CommRing R] (n m : Nat) (M : Fin m → Fin n → R) (φ : R → R),
        (∀ η : Fin m → R, ∀ ξ : Fin n → R,
          sumFin (fun i => η i * semilinearFrob M φ ξ i) =
          sumFin (fun j => cartierTrace M η j * φ (ξ j))) ∧
        ((∀ x : R, φ x = 0 → x = 0) →
          (∀ w : Fin n → R, ∃ η : Fin m → R, cartierTrace M η = w) →
          ∀ ξ : Fin n → R, (∀ i, semilinearFrob M φ ξ i = 0) → ∀ j, ξ j = 0) ∧
        ((1 : R) ≠ 0 →
          (∀ x : R, φ x = 0 → x = 0) →
          (∃ ξ : Fin n → R, (∃ j, ξ j ≠ 0) ∧ ∀ i, semilinearFrob M φ ξ i = 0) →
          ¬ (∀ w : Fin n → R, ∃ η : Fin m → R, cartierTrace M η = w)))) := by
  refine ⟨fun V z F hz e1 e2 he x h => iter_mono V z F hz e1 x h e2 he, ?_⟩
  intro R _ n m M φ
  refine ⟨dual_id R n m M φ, inj_of_surj R n m M φ, ?_⟩
  rintro _ hφ ⟨ξ, ⟨j, hj⟩, hF⟩ hs
  exact hj (inj_of_surj R n m M φ hφ hs ξ hF j)

end OMA.X178w5B

theorem OMA.solution : type_of% @OMA.S_mo_61300.main :=
  ⟨fun R _ d p e m Δ hp hΔ hred ξ hξ => OMA.X178w5B.part1 R d p e m Δ hp hΔ hred ξ hξ,
   fun R _ h2 h01 hred => OMA.X178w5B.part2 R h2 h01 hred,
   fun R _ hred => OMA.X178w5B.part3 R hred,
   OMA.X178w5B.part4⟩
