import OMAStatements.S_mo_227004
import Mathlib

open OMA.S_mo_227004

noncomputable def OMA.mo227004S {M N : ℕ → Type*} [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
    (f : ∀ i, M i →+ N i) (hbij : ∀ i : ℕ, 1 ≤ i → Function.Bijective (f i))
    (s₀ : N 0 →+ M 0) : ∀ i, N i →+ M i
  | 0 => s₀
  | k+1 => (AddEquiv.ofBijective (f (k+1)) (hbij (k+1) (by omega))).symm.toAddMonoidHom

theorem OMA.mo227004_part2 {A B : Type*} [AddCommGroup A] [AddCommGroup B] (j : A →+ B)
    (ht : IsTorsionFreeGroup B) (hr : IsRationalEquiv j)
    (s : B →+ A) (hs : ∀ x : A, s (j x) = x) : Function.Bijective j := by
  refine ⟨hr.1, fun y => ⟨s y, ?_⟩⟩
  obtain ⟨k, hk, x, hx⟩ := hr.2 y
  have hz : k • (y - j (s y)) = 0 := by
    rw [smul_sub, ← map_nsmul, ← map_nsmul, hx, hs]
    simp
  have := ht k _ hk hz
  exact (sub_eq_zero.mp this).symm

theorem OMA.solution : type_of% @OMA.S_mo_227004.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ n m e₁ e₂ he₁ he₂
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold karDirectSum
      rw [Matrix.fromBlocks_multiply]
      simp [he₁, he₂]
    · unfold karCompl
      simp [sub_mul, mul_sub, he₁]
    · unfold karCompl
      simp [mul_sub, he₁]
    · unfold karCompl
      simp [sub_mul, he₁]
    · unfold karCompl
      abel
  · intro A B _ _ j ht hr s hs
    exact OMA.mo227004_part2 j ht hr s hs
  · intro R M N _ _ actM actN hactM0 hactN_add f hf hinj hbij
    refine ⟨?_, ?_, ?_⟩
    · intro s hs i hi y
      obtain ⟨x, rfl⟩ := (hbij i hi).2 y
      rw [hs]
    · intro ht hr s hs i
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h
        exact OMA.mo227004_part2 (f 0) ht hr (s 0) (hs 0)
      · exact hbij i h
    · intro s₀ hs₀ heq0
      constructor
      · rintro ⟨s, hs0, hs, hseq⟩ i hi r y hy
        have hinj_s : Function.Injective (s i) := by
          intro a b hab
          obtain ⟨a', rfl⟩ := (hbij i hi).2 a
          obtain ⟨b', rfl⟩ := (hbij i hi).2 b
          rw [hs, hs] at hab
          rw [hab]
        apply hinj_s
        have := hseq i 0 r y
        rw [hs0, hy, hactM0] at this
        rw [map_zero]
        exact this
      · intro hker
        refine ⟨OMA.mo227004S f hbij s₀, rfl, ?_, ?_⟩
        · have hret : ∀ n x, OMA.mo227004S f hbij s₀ n (f n x) = x := by
            intro n x
            cases n with
            | zero => exact hs₀ x
            | succ k =>
              show (AddEquiv.ofBijective (f (k+1)) _).symm (f (k+1) x) = x
              exact (AddEquiv.ofBijective (f (k+1)) _).symm_apply_apply x
          exact hret
        · have hret : ∀ n x, OMA.mo227004S f hbij s₀ n (f n x) = x := by
            intro n x
            cases n with
            | zero => exact hs₀ x
            | succ k =>
              show (AddEquiv.ofBijective (f (k+1)) _).symm (f (k+1) x) = x
              exact (AddEquiv.ofBijective (f (k+1)) _).symm_apply_apply x
          intro i j r y
          cases j with
          | succ j =>
            obtain ⟨x, rfl⟩ := (hbij (j+1) (by omega)).2 y
            rw [← hf, hret, hret]
          | zero =>
            cases i with
            | zero => exact heq0 r y
            | succ k =>
              have hz : s₀ (y - f 0 (s₀ y)) = 0 := by
                rw [map_sub, hs₀, sub_self]
              have h1 := hactN_add (k+1) 0 r (f 0 (s₀ y)) (y - f 0 (s₀ y))
              rw [add_sub_cancel, hker (k+1) (by omega) r _ hz, add_zero (actN (k+1) 0 r (f 0 (s₀ y))), ← hf (k+1) 0 r (s₀ y)] at h1
              rw [h1, hret]
              rfl
