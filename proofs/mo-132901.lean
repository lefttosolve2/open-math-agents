import OMAStatements.S_mo_132901
import Mathlib

open Polynomial Module.End

private def walkBall {G : Type*} [Group G] [DecidableEq G] (a b : G) : ℕ → Finset G
  | 0 => {1}
  | k + 1 =>
    let S := walkBall a b k
    S ∪ S.image (· * a) ∪ S.image (· * b) ∪ S.image (· * b⁻¹)

private theorem walkBall_card {G : Type*} [Group G] [DecidableEq G] (a b : G) (k : ℕ) :
    (walkBall a b k).card ≤ 4 ^ k := by
  induction k with
  | zero => simp [walkBall]
  | succ k ih =>
    let S := walkBall a b k
    change (S ∪ S.image (· * a) ∪ S.image (· * b) ∪ S.image (· * b⁻¹)).card ≤ 4 ^ (k + 1)
    calc
      _ ≤ S.card + (S.image (· * a)).card + (S.image (· * b)).card +
          (S.image (· * b⁻¹)).card :=
        (Finset.card_union_le _ _).trans
          (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
      _ ≤ _ := by
        have ha : (S.image (· * a)).card ≤ S.card := Finset.card_image_le
        have hb : (S.image (· * b)).card ≤ S.card := Finset.card_image_le
        have hc : (S.image (· * b⁻¹)).card ≤ S.card := Finset.card_image_le
        change S.card ≤ 4 ^ k at ih
        rw [pow_succ]
        omega

private theorem flip_step {G : Type*} [Group G] (s i j : G) :
    j * s = i ↔ i * s⁻¹ = j := by
  constructor <;> intro h <;> rw [← h, mul_assoc] <;> simp

private theorem walk_recurrence {G : Type} [Group G] [Fintype G]
    (a b : G) (ha : a⁻¹ = a)
    (T : Module.End ℂ (G → ℂ))
    (hT : ∀ (f : G → ℂ) (g : G), T f g = f (g * a) + f (g * b) + f (g * b⁻¹))
    (hrat : ∀ μ, T.HasEigenvalue μ → ∃ q : ℚ, (q : ℂ) = μ) :
    T ^ 7 - (14 : ℕ) • T ^ 5 + (49 : ℕ) • T ^ 3 - (36 : ℕ) • T = 0 := by
  classical
  let Z : Matrix G G ℤ := fun i j =>
    (if i * a = j then 1 else 0) + (if i * b = j then 1 else 0) +
      (if i * b⁻¹ = j then 1 else 0)
  let A : Matrix G G ℂ := Z.map (Int.castRingHom ℂ)
  have hentry (i j : G) : A i j =
      (if i * a = j then 1 else 0) + (if i * b = j then 1 else 0) +
        (if i * b⁻¹ = j then 1 else 0) := by
    change (Int.castRingHom ℂ) (Z i j) = _
    simp only [Z, map_add]
    by_cases h₁ : i * a = j <;> by_cases h₂ : i * b = j <;>
      by_cases h₃ : i * b⁻¹ = j <;> simp [h₁, h₂, h₃]
  have hmat : A.toLin' = T := by
    apply (LinearMap.toMatrix' (R := ℂ)).injective
    rw [LinearMap.toMatrix'_toLin']
    apply Matrix.ext
    intro i j
    change A i j = T (Pi.single j (1 : ℂ)) i
    rw [hentry, hT]
    simp only [Pi.single_apply]
  have hHerm : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [hentry, hentry]
    have hstar (p : Prop) [Decidable p] :
        star (if p then (1 : ℂ) else 0) = (if p then 1 else 0) := by split <;> simp
    simp only [star_add, hstar]
    rw [flip_step a i j, flip_step b i j, flip_step b⁻¹ i j, ha, inv_inv]
    abel
  have hevint (μ : ℂ) (hμ : T.HasEigenvalue μ) : ∃ z : ℤ, μ = (z : ℂ) := by
    have hroot := (hasEigenvalue_iff_isRoot_charpoly T μ).mp hμ
    rw [← hmat, Matrix.charpoly_toLin', Matrix.charpoly_map] at hroot
    have hint : IsIntegral ℤ μ := by
      refine ⟨Z.charpoly, Z.charpoly_monic, ?_⟩
      simpa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def, Int.castRingHom] using hroot
    obtain ⟨q, hq⟩ := hrat μ hμ
    exact hint.exists_int_iff_exists_rat.mp ⟨q, hq.symm⟩
  have hevnorm (μ : ℂ) (hμ : T.HasEigenvalue μ) : ‖μ‖ ≤ 3 := by
    obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
    have hnorm : ‖T v‖ ≤ 3 * ‖v‖ := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro g
      rw [hT]
      calc
        _ ≤ ‖v (g * a)‖ + ‖v (g * b)‖ + ‖v (g * b⁻¹)‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ ≤ 3 * ‖v‖ := by
          linarith [norm_le_pi_norm v (g * a), norm_le_pi_norm v (g * b),
            norm_le_pi_norm v (g * b⁻¹)]
    rw [mem_eigenspace_iff.mp hv, norm_smul] at hnorm
    exact (mul_le_mul_iff_of_pos_right (norm_pos_iff.mpr hv0)).mp hnorm
  -- The seven possible eigenvalues are roots of this polynomial.
  let P : ℂ[X] := X ^ 7 - (14 : ℕ) • X ^ 5 + (49 : ℕ) • X ^ 3 - (36 : ℕ) • X
  let eig : G → ℂ := fun i => (hHerm.eigenvalues i : ℂ)
  have hP : aeval eig P = 0 := by
    ext i
    change Pi.evalAlgHom ℂ (fun _ : G => ℂ) i (aeval eig P) = 0
    rw [← aeval_algHom_apply]
    change aeval (eig i) P = 0
    have he : T.HasEigenvalue (eig i) := by
      rw [← hmat, hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
      apply Matrix.mem_spectrum_iff_isRoot_charpoly.mp
      rw [hHerm.spectrum_eq_image_range]
      exact ⟨hHerm.eigenvalues i, ⟨i, rfl⟩, rfl⟩
    obtain ⟨z, hz⟩ := hevint _ he
    have hle := hevnorm _ he
    rw [hz, Complex.norm_intCast, abs_le] at hle
    have hl : -3 ≤ z := by exact_mod_cast hle.1
    have hu : z ≤ 3 := by exact_mod_cast hle.2
    have hz' : z = -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
    rw [hz]
    rcases hz' with h | h | h | h | h | h | h <;> rw [h] <;>
      norm_num [P, nsmul_eq_mul]
  have hPA : aeval A P = 0 := by
    let diag := Matrix.diagonalAlgHom (n := G) (α := ℂ) ℂ
    let conj := (Unitary.conjStarAlgAut ℂ _ hHerm.eigenvectorUnitary).toAlgEquiv
    have hA : A = conj (diag eig) := hHerm.spectral_theorem
    rw [hA, aeval_algHom_apply, aeval_algHom_apply, hP, map_zero, map_zero]
  have hPT : aeval T P = 0 := by
    rw [← hmat]
    change aeval (Matrix.toLinAlgEquiv' A) P = 0
    rw [aeval_algHom_apply, hPA, map_zero]
  simpa only [P, map_sub, map_add, map_nsmul, map_pow, aeval_X] using hPT

theorem OMA.solution : type_of% @OMA.S_mo_132901.main := by
  classical
  refine ⟨4 ^ 6, ?_⟩
  intro G _ _ a b n _ hgen ha _ _ hrat
  let : Fintype G := Fintype.ofFinite G
  have ha' : a⁻¹ = a := by
    have h := pow_orderOf_eq_one a
    rw [ha, pow_two] at h
    exact inv_eq_of_mul_eq_one_right h
  have haa : a * a = 1 := by nth_rw 2 [← ha']; exact mul_inv_cancel a
  let φ : Representation ℂ G (G → ℂ) := TannakaDuality.FiniteGroup.rightRegular
  let T := φ a + φ b + φ b⁻¹
  have hT (f : G → ℂ) (g : G) : T f g = f (g * a) + f (g * b) + f (g * b⁻¹) := rfl
  have hrec := walk_recurrence a b ha' T hT (hrat (G → ℂ) φ)
  -- The coordinates of the powers applied to δ count walks from the identity.
  let δ : G → ℂ := Pi.single 1 1
  let w (k : ℕ) (g : G) := (T ^ k) δ g
  have hstep (k : ℕ) (g : G) :
      w (k + 1) g = w k (g * a) + w k (g * b) + w k (g * b⁻¹) := by
    change (T ^ (k + 1)) δ g = _
    rw [pow_succ', Module.End.mul_apply, hT]
  have hw0 (g : G) : w 0 g = if g = 1 then 1 else 0 := by
    simp [w, δ, Pi.single_apply]
  have hnneg (k : ℕ) (g : G) : 0 ≤ (w k g).re := by
    induction k generalizing g with
    | zero => rw [hw0]; split <;> norm_num
    | succ k ih =>
      rw [hstep]
      simp only [Complex.add_re]
      exact add_nonneg (add_nonneg (ih _) (ih _)) (ih _)
  have hreach (g : G) : ∃ k, 0 < (w k g).re := by
    have ha_step (y : G) (hy : ∃ k, 0 < (w k y).re) : ∃ k, 0 < (w k (y * a)).re := by
      obtain ⟨k, hk⟩ := hy
      refine ⟨k + 1, ?_⟩
      rw [hstep, mul_assoc y a a, haa, mul_one]
      simp only [Complex.add_re]
      linarith [hnneg k (y * a * b), hnneg k (y * a * b⁻¹)]
    have hb_step (y : G) (hy : ∃ k, 0 < (w k y).re) : ∃ k, 0 < (w k (y * b)).re := by
      obtain ⟨k, hk⟩ := hy
      refine ⟨k + 1, ?_⟩
      rw [hstep]
      simp only [Complex.add_re, mul_inv_cancel_right]
      linarith [hnneg k (y * b * a), hnneg k (y * b * b)]
    have hb_inv_step (y : G) (hy : ∃ k, 0 < (w k y).re) : ∃ k, 0 < (w k (y * b⁻¹)).re := by
      obtain ⟨k, hk⟩ := hy
      refine ⟨k + 1, ?_⟩
      rw [hstep]
      simp only [Complex.add_re, inv_mul_cancel_right]
      linarith [hnneg k (y * b⁻¹ * a), hnneg k (y * b⁻¹ * b⁻¹)]
    have hg : g ∈ Subgroup.closure ({a, b} : Set G) := by rw [hgen]; trivial
    refine Subgroup.closure_induction_right (p := fun x _ => ∃ k, 0 < (w k x).re)
      ⟨0, by simp [hw0]⟩ ?_ ?_ hg
    · intro y _ s hs hy
      rcases (show s = a ∨ s = b from by simpa using hs) with rfl | rfl
      · exact ha_step y hy
      · exact hb_step y hy
    · intro y _ s hs hy
      rcases (show s = a ∨ s = b from by simpa using hs) with rfl | rfl
      · simpa only [ha'] using ha_step y hy
      · exact hb_inv_step y hy
  have hsupport (k : ℕ) (g : G) : w k g ≠ 0 → g ∈ walkBall a b k := by
    induction k generalizing g with
    | zero =>
      by_cases hg : g = 1 <;> simp [hg, hw0, walkBall]
    | succ k ih =>
      intro h
      rw [hstep] at h
      have hor : w k (g * a) ≠ 0 ∨ w k (g * b) ≠ 0 ∨ w k (g * b⁻¹) ≠ 0 := by
        by_contra! hzero
        simp [hzero.1, hzero.2.1, hzero.2.2] at h
      simp only [walkBall, Finset.mem_union, Finset.mem_image]
      rcases hor with h | h | h
      · exact Or.inl (Or.inl (Or.inr ⟨g * a, ih _ h, by rw [mul_assoc, haa, mul_one]⟩))
      · exact Or.inr ⟨g * b, ih _ h, mul_inv_cancel_right g b⟩
      · exact Or.inl (Or.inr ⟨g * b⁻¹, ih _ h, inv_mul_cancel_right g b⟩)
  have hball {i j : ℕ} (h : i ≤ j) : walkBall a b i ⊆ walkBall a b j := by
    induction h with
    | refl => exact Finset.Subset.rfl
    | step _ ih =>
      exact ih.trans (fun _ hm => Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
  have hall (g : G) : g ∈ walkBall a b 6 := by
    by_contra hg
    -- The recurrence extends vanishing in degrees zero through six to all degrees.
    have hzero (k : ℕ) : w k g = 0 := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        by_cases hk : k ≤ 6
        · by_contra hn
          exact hg (hball hk (hsupport k g hn))
        · obtain ⟨l, rfl⟩ : ∃ l, k = l + 7 := ⟨k - 7, by omega⟩
          let ev : Module.End ℂ (G → ℂ) →+ ℂ :=
            { toFun := fun L => (T ^ l * L) δ g
              map_zero' := by simp
              map_add' := by intro L K; simp [mul_add] }
          have heval (j : ℕ) : ev (T ^ j) = w (l + j) g := by
            change (T ^ l * T ^ j) δ g = (T ^ (l + j)) δ g
            rw [pow_add]
          have heval₁ : ev T = w (l + 1) g := by simpa only [pow_one] using heval 1
          have h := congrArg ev hrec
          simp only [map_sub, map_add, map_nsmul, map_zero, heval, heval₁] at h
          simpa [ih (l + 5) (by omega), ih (l + 3) (by omega), ih (l + 1) (by omega)] using h
    obtain ⟨k, hk⟩ := hreach g
    simp [hzero k] at hk
  have heq : walkBall a b 6 = Finset.univ := Finset.eq_univ_of_forall hall
  simpa [heq, Nat.card_eq_fintype_card] using walkBall_card a b 6
