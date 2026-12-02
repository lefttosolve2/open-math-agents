import OMAStatements.S_mo_172350
import Mathlib

namespace W206K

open OMA.S_mo_172350

universe u

noncomputable def F {R : Type*} [CommRing R] (n : ℕ) (x a : Fin n → R) (m : Fin n → ℕ) : R :=
  (List.finRange n).foldr (fun i y => x i ^ m i * (y + a i * x i)) 1

lemma F_succ {R : Type*} [CommRing R] (n : ℕ) (x a : Fin (n + 1) → R) (m : Fin (n + 1) → ℕ) :
    F (n + 1) x a m = x 0 ^ m 0 * (F n (Fin.tail x) (Fin.tail a) (Fin.tail m) + a 0 * x 0) := by
  unfold F
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
  rfl

lemma F_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ)
    (x a : Fin n → R) (m : Fin n → ℕ) : φ (F n x a m) = F n (φ ∘ x) (φ ∘ a) m := by
  unfold F
  induction (List.finRange n) with
  | nil => simp
  | cons i l ih => simp [ih]

def K {R : Type*} [CommRing R] (x : R) : Ideal R where
  carrier := {y | ∃ a : R, ∃ m : ℕ, x ^ m * (y + a * x) = 0}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro y z ⟨a, m, ha⟩ ⟨b, k, hb⟩
    refine ⟨a + b, m + k, ?_⟩
    have : x ^ (m + k) * (y + z + (a + b) * x) =
        x ^ k * (x ^ m * (y + a * x)) + x ^ m * (x ^ k * (z + b * x)) := by ring
    rw [this, ha, hb]; ring
  smul_mem' := by
    rintro c y ⟨a, m, ha⟩
    refine ⟨c * a, m, ?_⟩
    have : x ^ m * (c • y + c * a * x) = c * (x ^ m * (y + a * x)) := by
      simp only [smul_eq_mul]; ring
    rw [this, ha, mul_zero]

lemma mem_K {R : Type*} [CommRing R] (x y : R) :
    y ∈ K x ↔ ∃ a : R, ∃ m : ℕ, x ^ m * (y + a * x) = 0 := Iff.rfl

lemma alg {R : Type*} [CommRing R] (n : ℕ) :
    dimensionLT R (n + 1) ↔ ∀ x : R, dimensionLT (R ⧸ K x) n := by
  constructor
  · intro h x0 y
    have hs := Ideal.Quotient.mk_surjective (I := K x0)
    choose Y hY using fun i => hs (y i)
    obtain ⟨a, m, ham⟩ := h (Fin.cons x0 Y)
    rw [← F, F_succ] at ham
    simp only [Fin.cons_zero, Fin.tail_cons] at ham
    refine ⟨(Ideal.Quotient.mk (K x0)) ∘ Fin.tail a, Fin.tail m, ?_⟩
    have hmem : F n Y (Fin.tail a) (Fin.tail m) ∈ K x0 := ⟨a 0, m 0, ham⟩
    have := (Ideal.Quotient.eq_zero_iff_mem.2 hmem)
    rw [F_map] at this
    have hy : (Ideal.Quotient.mk (K x0)) ∘ Y = y := funext hY
    rw [hy] at this
    exact this
  · intro h X
    obtain ⟨a', m', ham⟩ := h (X 0) ((Ideal.Quotient.mk (K (X 0))) ∘ Fin.tail X)
    have hs := Ideal.Quotient.mk_surjective (I := K (X 0))
    choose A hA using fun i => hs (a' i)
    have hA' : (Ideal.Quotient.mk (K (X 0))) ∘ A = a' := funext hA
    rw [← F, ← hA', ← F_map] at ham
    obtain ⟨b, k, hbk⟩ := (mem_K _ _).1 (Ideal.Quotient.eq_zero_iff_mem.1 ham)
    refine ⟨Fin.cons b A, Fin.cons k m', ?_⟩
    rw [← F, F_succ]
    simp only [Fin.cons_zero, Fin.tail_cons]
    exact hbk

lemma base (R : Type*) [CommRing R] : dimensionLT R 0 ↔ ringKrullDim R < (0 : ℕ) := by
  rw [ringKrullDim, Order.krullDim_lt_coe_iff]
  constructor
  · intro h l
    obtain ⟨a, m, ham⟩ := h Fin.elim0
    have h10 : (1 : R) = 0 := by simpa using ham
    have : Subsingleton R := subsingleton_iff_zero_eq_one.1 h10.symm
    have := (PrimeSpectrum.isEmpty_iff_subsingleton (R := R)).2 this
    exact isEmptyElim (l 0)
  · intro h x
    refine ⟨Fin.elim0, Fin.elim0, ?_⟩
    have : IsEmpty (PrimeSpectrum R) := ⟨fun P => by
      have := h (RelSeries.singleton _ P); simp at this⟩
    have := (PrimeSpectrum.isEmpty_iff_subsingleton (R := R)).1 this
    exact Subsingleton.elim _ _

lemma prime_step {R : Type*} [CommRing R] (n : ℕ) :
    ringKrullDim R < ((n + 1 : ℕ) : WithBot ℕ∞) ↔
      ∀ x : R, ringKrullDim (R ⧸ K x) < (n : WithBot ℕ∞) := by
  simp only [ringKrullDim_quotient]
  rw [ringKrullDim, Order.krullDim_lt_coe_iff]
  simp only [Order.krullDim_lt_coe_iff]
  constructor
  · intro h x l
    by_contra hl
    push Not at hl
    set Q0 := (l.head).1 with hQ0
    have hKQ : (K x : Set R) ⊆ Q0.asIdeal := l.head.2
    have hxQ : x ∈ Q0.asIdeal := hKQ ⟨-1, 0, by ring⟩
    let S : Submonoid R := Submonoid.powers x ⊔ Q0.asIdeal.primeCompl
    have hdis : Disjoint ((⊥ : Ideal R) : Set R) S := by
      rw [Set.disjoint_left]
      intro z hz hzS
      have hz0 : z = 0 := by simpa using hz
      obtain ⟨y, hy, w, hw, hyw⟩ := Submonoid.mem_sup.1 hzS
      obtain ⟨k, rfl⟩ := hy
      apply hw
      apply hKQ
      exact ⟨0, k, by rw [hz0] at hyw; simpa using hyw⟩
    obtain ⟨P, hP, -, hPS⟩ := Ideal.exists_le_prime_disjoint ⊥ S hdis
    have hxP : x ∉ P := fun hx => Set.disjoint_left.1 hPS hx
      (Submonoid.mem_sup_left (Submonoid.mem_powers x))
    have hPQ : P ≤ Q0.asIdeal := by
      intro z hz
      by_contra hzQ
      exact Set.disjoint_left.1 hPS hz (Submonoid.mem_sup_right hzQ)
    let P' : PrimeSpectrum R := ⟨P, hP⟩
    have hlt : P' < Q0 := lt_of_le_of_ne hPQ (fun he => hxP (by
      have e2 : P'.asIdeal = Q0.asIdeal := congrArg PrimeSpectrum.asIdeal he
      show x ∈ P'.asIdeal
      rw [e2]; exact hxQ))
    let l2 := (l.map Subtype.val (fun _ _ h => h)).cons P' hlt
    have := h l2
    have hl2 : l2.length = l.length + 1 := by
      show 0 + l.length + 1 = l.length + 1
      omega
    omega
  · intro h l
    by_contra hl
    push Not at hl
    have hlen : 0 < l.length := by omega
    have h01 : l 0 < l 1 := l.strictMono (by
      rw [Fin.lt_def]; simp [ Nat.mod_eq_of_lt (by omega : 1 < l.length + 1)])
    obtain ⟨x, hx1, hx0⟩ := SetLike.exists_of_lt
      (show (l 0).asIdeal < (l 1).asIdeal from h01)
    have hK : ∀ i : Fin (l.length + 1), 1 ≤ i → (K x : Set R) ⊆ (l i).asIdeal := by
      intro i hi y ⟨a, m, ham⟩
      have hle : (l 1).asIdeal ≤ (l i).asIdeal := l.strictMono.monotone hi
      apply hle
      have h0 : x ^ m * (y + a * x) ∈ (l 0).asIdeal := by rw [ham]; exact Ideal.zero_mem _
      have h1 : y + a * x ∈ (l 0).asIdeal :=
        ((l 0).2.mem_or_mem h0).resolve_left (fun hxm => hx0 ((l 0).2.mem_of_pow_mem _ hxm))
      have h2 : y + a * x ∈ (l 1).asIdeal := h01.le h1
      have h3 : a * x ∈ (l 1).asIdeal := Ideal.mul_mem_left _ _ hx1
      have := Ideal.sub_mem _ h2 h3
      simpa using this
    let l2 : LTSeries (PrimeSpectrum.zeroLocus (R := R) (K x)) :=
      LTSeries.mk (l.length - 1)
        (fun i => ⟨l ⟨i.1 + 1, by omega⟩, hK _ (by rw [Fin.le_def]; simp [
          Nat.mod_eq_of_lt (by omega : 1 < l.length + 1)])⟩)
        (by
          intro i j hij
          show l _ < l _
          apply l.strictMono
          rw [Fin.lt_def]
          simp only
          have := Fin.lt_def.1 hij
          omega)
    have := h x l2
    have hl2 : l2.length = l.length - 1 := rfl
    omega

theorem dimLT_iff : ∀ (n : ℕ) (R : Type u) [CommRing R],
    dimensionLT R n ↔ ringKrullDim R < (n : WithBot ℕ∞) := by
  intro n
  induction n with
  | zero => intro R _; exact_mod_cast base R
  | succ n ih =>
    intro R _
    rw [alg, prime_step]
    exact forall_congr' fun x => ih (R ⧸ K x)

lemma withbot_lemma (d : WithBot ℕ∞) (n : ℕ) :
    d + 1 < ((n + 1 : ℕ) : WithBot ℕ∞) ↔ d < (n : WithBot ℕ∞) := by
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
        exact absurd h (by
          rw [← WithBot.coe_natCast, WithBot.coe_lt_coe]; exact not_lt.2 le_top)
      · intro h
        exfalso
        rw [← WithBot.coe_natCast, WithBot.coe_lt_coe] at h
        exact absurd h (not_lt.2 le_top)
    | coe k =>
      have e1 : ((k : ℕ∞) : WithBot ℕ∞) + 1 = (((k + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
        push_cast; rfl
      rw [e1, ← WithBot.coe_natCast, ← WithBot.coe_natCast, WithBot.coe_lt_coe,
        WithBot.coe_lt_coe, Nat.cast_lt, Nat.cast_lt]
      omega

end W206K

theorem OMA.solution : type_of% @OMA.S_mo_172350.main := by
  intro R _ _ n
  rw [W206K.dimLT_iff, W206K.dimLT_iff, Polynomial.ringKrullDim_of_isNoetherianRing]
  exact W206K.withbot_lemma _ n
