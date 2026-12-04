import OMAStatements.S_mo_82448

open OMA.S_mo_82448 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_82448.main := by
  constructor
  · intro s t hs ht
    unfold f φ
    dsimp only
    field_simp
    ring
  · intro h hh
    rintro ⟨g, hg⟩
    let flip : MvPolynomial (Fin 2) ℂ := bind₁ (fun i => -(X i)) h
    have hflip (x : Fin 2 → ℂ) : eval x flip = eval (fun i => -x i) h := by
      change eval₂Hom (RingHom.id ℂ) x (bind₁ (fun i => -(X i)) h) = _
      rw [eval₂Hom_bind₁]
      have he : (fun i : Fin 2 => eval₂Hom (RingHom.id ℂ) x (-(X i))) = fun i => -x i := by
        funext i
        rw [map_neg, eval₂Hom_X']
      rw [he]
      rfl
    have hf : flip ≠ 0 := by
      intro hz
      apply hh
      apply MvPolynomial.funext
      intro x
      have he := hflip (fun i => -x i)
      rw [hz, map_zero] at he
      simpa using he.symm
    let p : MvPolynomial (Fin 2) ℂ := X 0 * X 1 * h * flip
    have hp : p ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) hh) hf
    have hpEval : ∃ x : Fin 2 → ℂ, eval x p ≠ 0 := by
      by_contra! hn
      apply hp
      apply MvPolynomial.funext
      simpa using hn
    obtain ⟨x, hx⟩ := hpEval
    have hx' : x 0 * x 1 * eval x h * eval (fun i => -x i) h ≠ 0 := by
      simpa [p, map_mul, hflip] using hx
    have hs : x 0 ≠ 0 := by intro hz; simp [hz] at hx'
    have ht : x 1 ≠ 0 := by intro hz; simp [hz] at hx'
    have h₁ : eval ![x 0, x 1] h ≠ 0 := by
      have he : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
      rw [he]
      intro hz
      simp [hz] at hx'
    have h₂ : eval ![-x 0, -x 1] h ≠ 0 := by
      have he : ![-x 0, -x 1] = fun i => -x i := by funext i; fin_cases i <;> rfl
      rw [he]
      intro hz
      simp [hz] at hx'
    have hφ : φ (-x 0) (-x 1) = φ (x 0) (x 1) := by
      unfold φ
      apply Prod.ext
      · dsimp only
        field_simp <;> ring
      · apply Prod.ext <;> dsimp only <;> field_simp <;> ring
    have he₁ := hg (x 0) (x 1) hs ht h₁
    have he₂ := hg (-x 0) (-x 1) (neg_ne_zero.mpr hs) (neg_ne_zero.mpr ht) h₂
    rw [hφ, he₁] at he₂
    have hz : x 0 = -x 0 := congrArg Prod.fst he₂
    apply hs
    linear_combination hz / 2
