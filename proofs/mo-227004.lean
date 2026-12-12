import OMAStatements.S_mo_227004
import Mathlib
-- Credit: @pankajarm
namespace OMA.X186w1A

open OMA.S_mo_227004

theorem partOne {R : Type*} [Ring R] {n m : ℕ}
    (e₁ : Matrix (Fin n) (Fin n) R) (e₂ : Matrix (Fin m) (Fin m) R)
    (h1 : e₁ * e₁ = e₁) (h2 : e₂ * e₂ = e₂) :
    karDirectSum e₁ e₂ * karDirectSum e₁ e₂ = karDirectSum e₁ e₂ ∧
      karCompl e₁ * karCompl e₁ = karCompl e₁ ∧
      e₁ * karCompl e₁ = 0 ∧ karCompl e₁ * e₁ = 0 ∧ e₁ + karCompl e₁ = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [karDirectSum, Matrix.fromBlocks_multiply, h1, h2]
  · simp only [karCompl, sub_mul, mul_sub, one_mul, mul_one, h1]; abel
  · simp [karCompl, mul_sub, h1]
  · simp [karCompl, sub_mul, h1]
  · simp [karCompl]

theorem partTwo {A B : Type*} [AddCommGroup A] [AddCommGroup B] (j : A →+ B)
    (htf : IsTorsionFreeGroup B) (hrat : IsRationalEquiv j)
    (s : B →+ A) (hs : ∀ x : A, s (j x) = x) : Function.Bijective j := by
  refine ⟨hrat.1, fun y => ⟨s y, ?_⟩⟩
  obtain ⟨k, hk, x, hx⟩ := hrat.2 y
  have h1 : k • s y = x := by
    rw [← map_nsmul, hx, hs]
  have h2 : k • (y - j (s y)) = 0 := by
    rw [smul_sub, ← map_nsmul, h1, hx, sub_self]
  have := htf k _ hk h2
  exact (sub_eq_zero.mp this).symm

theorem partThree {R M N : ℕ → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
    (actM : ∀ i j, R i → M j → M (i + j))
    (actN : ∀ i j, R i → N j → N (i + j))
    (hactM0 : ∀ i j (r : R i), actM i j r 0 = 0)
    (hactN_add : ∀ i j (r : R i) (y₁ y₂ : N j), actN i j r (y₁ + y₂) = actN i j r y₁ + actN i j r y₂)
    (f : ∀ i, M i →+ N i)
    (hf : ∀ i j (r : R i) (x : M j), f (i + j) (actM i j r x) = actN i j r (f j x))
    (hinj : Function.Injective (f 0))
    (hbij : ∀ i : ℕ, 1 ≤ i → Function.Bijective (f i)) :
      (∀ s : ∀ i, N i →+ M i, (∀ i x, s i (f i x) = x) →
        ∀ i : ℕ, 1 ≤ i → ∀ y : N i, f i (s i y) = y) ∧
      (IsTorsionFreeGroup (N 0) → IsRationalEquiv (f 0) →
        ∀ s : ∀ i, N i →+ M i, (∀ i x, s i (f i x) = x) →
          ∀ i : ℕ, Function.Bijective (f i)) ∧
      (∀ s₀ : N 0 →+ M 0,
        (∀ x : M 0, s₀ (f 0 x) = x) →
        (∀ (r : R 0) (y : N 0), s₀ (actN 0 0 r y) = actM 0 0 r (s₀ y)) →
        ((∃ s : ∀ i, N i →+ M i,
            s 0 = s₀ ∧
            (∀ i x, s i (f i x) = x) ∧
            (∀ i j (r : R i) (y : N j), s (i + j) (actN i j r y) = actM i j r (s j y))) ↔
        (∀ i : ℕ, 1 ≤ i → ∀ (r : R i) (y : N 0), s₀ y = 0 → actN i 0 r y = 0))) := by
  have retr : ∀ s : ∀ i, N i →+ M i, (∀ i x, s i (f i x) = x) →
      ∀ i : ℕ, 1 ≤ i → ∀ y : N i, f i (s i y) = y := by
    intro s hs i hi y
    obtain ⟨x, rfl⟩ := (hbij i hi).2 y
    rw [hs]
  have finj : ∀ i, Function.Injective (f i) := by
    intro i
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; exact hinj
    · exact (hbij i h).1
  refine ⟨retr, ?_, ?_⟩
  · intro htf hrat s hs i
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; exact partTwo (f 0) htf hrat (s 0) (hs 0)
    · exact hbij i h
  · intro s₀ hs₀ heq0
    constructor
    · rintro ⟨s, hs0, hs, hseq⟩ i hi r y hy
      have h1 := hseq i 0 r y
      rw [hs0, hy, hactM0] at h1
      have h2 := retr s hs i hi (actN i 0 r y)
      rw [← h2]
      rw [show (s i) (actN i 0 r y) = 0 from h1, map_zero]
    · intro hker
      let s : ∀ i, N i →+ M i := fun i =>
        match i with
        | 0 => s₀
        | k + 1 => (AddEquiv.ofBijective (f (k + 1)) (hbij (k + 1) (by omega))).symm.toAddMonoidHom
      have hs : ∀ i x, s i (f i x) = x := by
        intro i x
        match i with
        | 0 => exact hs₀ x
        | k + 1 =>
          change (AddEquiv.ofBijective (f (k + 1)) (hbij (k + 1) (by omega))).symm (f (k + 1) x) = x
          exact (AddEquiv.ofBijective (f (k + 1)) (hbij (k + 1) (by omega))).symm_apply_apply x
      refine ⟨s, rfl, hs, ?_⟩
      intro i j r y
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        rcases Nat.eq_zero_or_pos i with hi | hi
        · subst hi
          exact heq0 r y
        · have hdec : y = f 0 (s₀ y) + (y - f 0 (s₀ y)) := by abel
          have hz : actN i 0 r (y - f 0 (s₀ y)) = 0 :=
            hker i hi r _ (by rw [map_sub, hs₀, sub_self])
          apply finj (i + 0)
          rw [retr s hs (i + 0) (by omega), hf]
          show actN i 0 r y = actN i 0 r (f 0 (s₀ y))
          conv_lhs => rw [hdec]
          rw [hactN_add, hz]; exact add_zero _
      · apply finj (i + j)
        rw [retr s hs (i + j) (by omega), hf, retr s hs j hj]

theorem solution' : type_of% @OMA.S_mo_227004.main :=
  ⟨fun e₁ e₂ h1 h2 => partOne e₁ e₂ h1 h2,
   fun j htf hrat s hs => partTwo j htf hrat s hs,
   fun actM actN hactM0 hactN_add f hf hinj hbij =>
     partThree actM actN hactM0 hactN_add f hf hinj hbij⟩

end OMA.X186w1A

theorem OMA.solution : type_of% @OMA.S_mo_227004.main := OMA.X186w1A.solution'
