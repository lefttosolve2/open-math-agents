import OMAStatements.S_mo_172350
import Mathlib

open OMA.S_mo_172350

namespace OMA.P_mo_172350

universe u

theorem map_foldr {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (x a : Fin n → R) (m : Fin n → ℕ) (L : List (Fin n)) :
    f (L.foldr (fun i y => x i ^ m i * (y + a i * x i)) 1) =
      L.foldr (fun i y => f (x i) ^ m i * (y + f (a i) * f (x i))) 1 := by
  induction L with
  | nil => simp
  | cons i L ih => simp [List.foldr_cons, ih]

theorem foldr_succ {R : Type*} [CommRing R] {n : ℕ} (x a : Fin (n + 1) → R) (m : Fin (n + 1) → ℕ) :
    (List.finRange (n + 1)).foldr (fun i y => x i ^ m i * (y + a i * x i)) 1 =
      x 0 ^ m 0 * ((List.finRange n).foldr
        (fun i y => x i.succ ^ m i.succ * (y + a i.succ * x i.succ)) 1 + a 0 * x 0) := by
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]

/-- The boundary ideal `x R + (0 : x^∞)`, written as `{y | ∃ a m, x ^ m (y + a x) = 0}`. -/
def J {R : Type*} [CommRing R] (x : R) : Ideal R where
  carrier := {y | ∃ a : R, ∃ m : ℕ, x ^ m * (y + a * x) = 0}
  add_mem' := by
    rintro y z ⟨a, m, h⟩ ⟨b, k, h'⟩
    exact ⟨a + b, m + k, by rw [pow_add]; linear_combination x ^ k * h + x ^ m * h'⟩
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro c y ⟨a, m, h⟩
    exact ⟨c * a, m, by simp only [smul_eq_mul]; linear_combination c * h⟩

theorem mem_J {R : Type*} [CommRing R] (x y : R) : y ∈ J x ↔ ∃ a : R, ∃ m : ℕ, x ^ m * (y + a * x) = 0 :=
  Iff.rfl

theorem test_succ (R : Type u) [CommRing R] (n : ℕ) :
    dimensionLT R (n + 1) ↔ ∀ x0 : R, dimensionLT (R ⧸ J x0) n := by
  constructor
  · intro h x0 xb
    let x' : Fin n → R := fun i => (Ideal.Quotient.mk_surjective (xb i)).choose
    have hx' : ∀ i, Ideal.Quotient.mk (J x0) (x' i) = xb i :=
      fun i => (Ideal.Quotient.mk_surjective (xb i)).choose_spec
    obtain ⟨a, m, hm⟩ := h (Fin.cons x0 x')
    rw [foldr_succ] at hm
    simp only [Fin.cons_zero, Fin.cons_succ] at hm
    refine ⟨fun i => Ideal.Quotient.mk (J x0) (a i.succ), fun i => m i.succ, ?_⟩
    have hmem : (List.finRange n).foldr
        (fun i y => x' i ^ m i.succ * (y + a i.succ * x' i)) 1 ∈ J x0 := ⟨a 0, m 0, hm⟩
    have := (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
    rw [map_foldr (Ideal.Quotient.mk (J x0)) x' (fun i => a i.succ) (fun i => m i.succ)] at this
    simpa only [hx'] using this
  · intro h x
    obtain ⟨ab, m', hm'⟩ := h (x 0) (fun i => Ideal.Quotient.mk (J (x 0)) (x i.succ))
    let a' : Fin n → R := fun i => (Ideal.Quotient.mk_surjective (ab i)).choose
    have ha' : ∀ i, Ideal.Quotient.mk (J (x 0)) (a' i) = ab i :=
      fun i => (Ideal.Quotient.mk_surjective (ab i)).choose_spec
    have hz : Ideal.Quotient.mk (J (x 0)) ((List.finRange n).foldr
        (fun i y => x i.succ ^ m' i * (y + a' i * x i.succ)) 1) = 0 := by
      rw [map_foldr (Ideal.Quotient.mk (J (x 0))) (fun i => x i.succ) a' m']
      simpa only [ha'] using hm'
    obtain ⟨a0, m0, h0⟩ := Ideal.Quotient.eq_zero_iff_mem.mp hz
    refine ⟨Fin.cons a0 a', Fin.cons m0 m', ?_⟩
    rw [foldr_succ]
    simpa only [Fin.cons_zero, Fin.cons_succ] using h0

theorem test_zero (R : Type u) [CommRing R] : dimensionLT R 0 ↔ (1 : R) = 0 := by
  constructor
  · intro h
    obtain ⟨_, _, h⟩ := h Fin.elim0
    simpa using h
  · intro h x
    exact ⟨Fin.elim0, Fin.elim0, by simpa using h⟩

theorem dim_zero (R : Type u) [CommRing R] : ringKrullDim R < ((0 : ℕ) : WithBot ℕ∞) ↔ (1 : R) = 0 := by
  rw [ringKrullDim, Order.krullDim_lt_coe_iff]
  constructor
  · intro h
    by_contra h1
    haveI : Nontrivial R := ⟨⟨1, 0, h1⟩⟩
    obtain ⟨M, hM⟩ := Ideal.exists_maximal R
    have := h (RelSeries.singleton _ ⟨M, hM.isPrime⟩)
    simp at this
  · intro h l
    exfalso
    have hp := (l 0).2
    exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr (by rw [h]; exact Ideal.zero_mem _))

theorem dim_succ (R : Type u) [CommRing R] (n : ℕ) :
    ringKrullDim R < ((n + 1 : ℕ) : WithBot ℕ∞) ↔
      ∀ x0 : R, ringKrullDim (R ⧸ J x0) < (n : WithBot ℕ∞) := by
  simp only [ringKrullDim, Order.krullDim_lt_coe_iff]
  constructor
  · intro h x0 l
    let e := (J x0).primeSpectrumQuotientOrderIsoZeroLocus
    let f : PrimeSpectrum (R ⧸ J x0) → PrimeSpectrum R := fun p => (e p).1
    have hf : StrictMono f := fun a b hab => by
      have := e.strictMono hab
      exact this
    let l' := l.map f hf
    set Q := l'.head with hQ
    have hQJ : ((J x0 : Ideal R) : Set R) ⊆ Q.asIdeal := (e l.head).2
    have hx0Q : x0 ∈ Q.asIdeal := hQJ ⟨-1, 0, by ring⟩
    let S : Submonoid R :=
      { carrier := {z | ∃ s : R, s ∉ Q.asIdeal ∧ ∃ k : ℕ, z = s * x0 ^ k}
        mul_mem' := by
          rintro z w ⟨s, hs, k, rfl⟩ ⟨t, ht, k', rfl⟩
          exact ⟨s * t, fun hst => (Q.2.mem_or_mem hst).elim hs ht, k + k', by ring⟩
        one_mem' := ⟨1, fun h => Q.2.ne_top ((Ideal.eq_top_iff_one _).mpr h), 0, by simp⟩ }
    have hd : Disjoint ((⊥ : Ideal R) : Set R) S := by
      rw [Set.disjoint_left]
      rintro z hz ⟨s, hs, k, rfl⟩
      have h0 : s * x0 ^ k = 0 := by simpa using hz
      exact hs (hQJ ⟨0, k, by linear_combination h0⟩)
    obtain ⟨P, hP, -, hPS⟩ := Ideal.exists_le_prime_disjoint ⊥ S hd
    have hPQ : (⟨P, hP⟩ : PrimeSpectrum R) < Q := by
      rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
      refine lt_of_le_of_ne (fun p hp => ?_) (fun hEq => ?_)
      · by_contra hpQ
        exact Set.disjoint_left.mp hPS hp ⟨p, hpQ, 0, by simp⟩
      · have : x0 ∈ P := by
          have := hx0Q; rw [← hEq] at this; exact this
        exact Set.disjoint_left.mp hPS this ⟨1, fun h => Q.2.ne_top ((Ideal.eq_top_iff_one _).mpr h),
          1, by simp⟩
    have := h (l'.cons ⟨P, hP⟩ hPQ)
    simp only [RelSeries.cons_length, l', LTSeries.map_length] at this
    omega
  · intro h l
    by_cases hl : l.length = 0
    · omega
    have h01 : (0 : Fin (l.length + 1)) < 1 := by
      rw [Fin.lt_iff_val_lt_val, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      omega
    have hlt := l.strictMono h01
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hlt
    obtain ⟨x0, hx1, hx0⟩ := SetLike.exists_of_lt hlt
    let t := l.tail hl
    have hJ1 : ((J x0 : Ideal R) : Set R) ⊆ (l 1).asIdeal := by
      rintro y ⟨a, m, hy⟩
      have hm : x0 ^ m * (y + a * x0) ∈ (l 0).asIdeal := by rw [hy]; exact Ideal.zero_mem _
      rcases (l 0).2.mem_or_mem hm with h1 | h1
      · exact absurd ((l 0).2.mem_of_pow_mem _ h1) hx0
      · have hle01 : (l 0).asIdeal ≤ (l 1).asIdeal := (l.strictMono h01).le
        have h2 : y + a * x0 ∈ (l 1).asIdeal := hle01 h1
        have h3 : a * x0 ∈ (l 1).asIdeal := Ideal.mul_mem_left _ a hx1
        have := Ideal.sub_mem _ h2 h3
        simpa using this
    have hJt : ∀ i, ((J x0 : Ideal R) : Set R) ⊆ (t i).asIdeal := by
      intro i
      have hle : t.head ≤ t i := LTSeries.head_le t i
      rw [RelSeries.head_tail] at hle
      have hle' : (l 1).asIdeal ≤ (t i).asIdeal := hle
      exact hJ1.trans hle'
    let t' : LTSeries (PrimeSpectrum.zeroLocus ((J x0 : Ideal R) : Set R)) :=
      { length := t.length
        toFun := fun i => ⟨t i, hJt i⟩
        step := fun i => t.step i }
    let e := (J x0).primeSpectrumQuotientOrderIsoZeroLocus
    have := h x0 (t'.map e.symm e.symm.strictMono)
    simp only [LTSeries.map_length, t', t, RelSeries.tail_length] at this
    omega

theorem CL : ∀ (n : ℕ) (R : Type u) [CommRing R],
    dimensionLT R n ↔ ringKrullDim R < (n : WithBot ℕ∞)
  | 0, R, _ => by rw [test_zero, dim_zero]
  | n + 1, R, _ => by
    rw [test_succ, dim_succ]
    exact forall_congr' fun x0 => CL n (R ⧸ J x0)

end OMA.P_mo_172350

open OMA.P_mo_172350 in
theorem OMA.solution : type_of% @OMA.S_mo_172350.main := by
  intro R _ _ n
  rw [CL (n + 1) (Polynomial R), CL n R, Polynomial.ringKrullDim_of_isNoetherianRing]
  generalize ringKrullDim R = d
  induction d using WithBot.recBotCoe with
  | bot => simp
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      constructor
      · intro h
        exfalso
        have : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
          rw [← WithBot.coe_one, ← WithBot.coe_add, top_add]
        rw [this] at h
        exact absurd h (not_lt.mpr (WithBot.coe_le_coe.mpr le_top))
      · intro h
        exact absurd h (not_lt.mpr (WithBot.coe_le_coe.mpr le_top))
    | coe k =>
      norm_cast
      omega
