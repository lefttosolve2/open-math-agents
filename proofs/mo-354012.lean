import OMAStatements.S_mo_354012
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_354012

namespace X177w6C

theorem evenDim {F : Type} [Field F] (hF : ∀ a b : F, a * a + b * b = 0 → a = 0 ∧ b = 0)
    (d : Nat) (J : (Fin d → F) → (Fin d → F))
    (hadd : ∀ u v, J (fun i => u i + v i) = fun i => J u i + J v i)
    (hsmul : ∀ c v, J (fun i => c * v i) = fun i => c * J v i)
    (hJJ : ∀ v, J (J v) = fun i => -v i) : d % 2 = 0 := by
  let L : (Fin d → F) →ₗ[F] (Fin d → F) :=
    { toFun := J, map_add' := fun u v => hadd u v, map_smul' := fun c v => hsmul c v }
  have hLL : L * L = -LinearMap.id := by
    apply LinearMap.ext; intro v; exact hJJ v
  have hM : LinearMap.toMatrix' L * LinearMap.toMatrix' L = -1 := by
    rw [← LinearMap.toMatrix'_mul, hLL, map_neg, LinearMap.toMatrix'_id]
  have hdet := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one] at hdet
  by_contra hodd
  have : Odd d := Nat.odd_iff.mpr (by omega)
  rw [this.neg_one_pow] at hdet
  have := (hF (Matrix.det (LinearMap.toMatrix' L)) 1 (by rw [hdet]; ring)).2
  exact one_ne_zero this

theorem parSL (n : Nat) (h : 1 ≤ n) : dimSL n % 2 = 0 ↔ n % 2 = 1 := by
  unfold dimSL
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : (m + 1) * (m + 1) - 1 = m * (m + 2) := by
    rw [Nat.sub_eq_of_eq_add]; ring
  rw [this, Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
    · have h2 : (m + 2) % 2 = m % 2 := by omega
      rw [h2, h]; omega

theorem parSO (n : Nat) : dimSO n % 2 = 0 ↔ n % 4 = 0 ∨ n % 4 = 1 := by
  unfold dimSO
  have key : n * (n - 1) % 4 = (n % 4) * ((n + 3) % 4) % 4 := by
    rcases n with _ | m
    · simp
    · rw [Nat.mul_mod]; congr 2; omega
  have hr : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize hX : n * (n - 1) = X at key
  interval_cases h : n % 4 <;>
    · have h3 : (n + 3) % 4 = (3 + n % 4) % 4 := by omega
      rw [h3, h] at key; norm_num at key; omega

theorem parSp (n : Nat) : dimSp n % 2 = 0 ↔ n % 2 = 0 := by
  unfold dimSp
  rw [Nat.mul_mod]
  have : (2 * n + 1) % 2 = 1 := by omega
  rw [this, mul_one, Nat.mod_mod]

theorem part3 {V : Type} (zero : V) (add sub : V → V → V) (neg : V → V) (br : V → V → V) (J : V → V)
      (h1 : ∀ x : V, add x zero = x)
      (h2 : ∀ x : V, add zero x = x)
      (h3 : ∀ x y : V, add x y = add y x)
      (h4 : ∀ x y z : V, add (add x y) z = add x (add y z))
      (h5 : ∀ x : V, add x (neg x) = zero)
      (h6 : ∀ x y : V, sub x y = add x (neg y))
      (_h7 : ∀ x y : V, neg (add x y) = add (neg x) (neg y))
      (_h8 : ∀ x : V, neg (neg x) = x)
      (hJa : ∀ x y : V, J (add x y) = add (J x) (J y))
      (hJn : ∀ x : V, J (neg x) = neg (J x))
      (hJJ : ∀ x : V, J (J x) = neg x)
      (_hb1 : ∀ x y z : V, br (add x y) z = add (br x z) (br y z))
      (_hb2 : ∀ x y z : V, br x (add y z) = add (br x y) (br x z))
      (hb3 : ∀ x y : V, br (neg x) y = neg (br x y))
      (hb4 : ∀ x y : V, br x (neg y) = neg (br x y)) (x y : V) :
      nijenhuis add sub br J x y = zero ↔
        ∃ z : V, cplxBracket add sub br (x, neg (J x)) (y, neg (J y)) = (z, neg (J z)) := by
  letI iA : Add V := ⟨add⟩
  letI iZ : Zero V := ⟨zero⟩
  letI iN : Neg V := ⟨neg⟩
  letI iS : Sub V := ⟨sub⟩
  letI G : AddCommGroup V :=
    { add_assoc := h4, zero_add := h2,
      add_zero := h1, nsmul := nsmulRec, zsmul := zsmulRec,
      neg_add_cancel := fun a => (h3 _ _).trans (h5 a), add_comm := h3,
      sub_eq_add_neg := h6 }
  have ea : ∀ a b, add a b = a + b := fun _ _ => rfl
  have es : ∀ a b, sub a b = a - b := fun _ _ => rfl
  have en : ∀ a, neg a = -a := fun _ => rfl
  have ez : zero = 0 := rfl
  let Jh : V →+ V := AddMonoidHom.mk' J hJa
  have hJ : ∀ a, J a = Jh a := fun _ => rfl
  simp only [nijenhuis, cplxBracket, hb3, hb4] at *
  simp only [ea, es, en, ez] at *
  simp only [hJ] at *
  set A := br (Jh x) (Jh y)
  set B := br x y
  set C := br (Jh x) y
  set D := br x (Jh y)
  constructor
  · intro h
    have hc : Jh (C + D) = A - B := by
      have := sub_eq_zero.mp h
      exact this.symm
    have h2 := congrArg Jh hc
    rw [hJJ, map_sub] at h2
    refine ⟨B - A, ?_⟩
    rw [Prod.mk.injEq]
    refine ⟨by abel, ?_⟩
    rw [map_sub]
    calc -D + -C = -(C + D) := by abel
      _ = Jh A - Jh B := h2
      _ = -(Jh B - Jh A) := by abel
  · rintro ⟨z, hz⟩
    rw [Prod.mk.injEq] at hz
    obtain ⟨hz1, hz2⟩ := hz
    have hzz : z = B - A := by rw [← hz1]; abel
    subst hzz
    have h3 : C + D = Jh (B - A) := by
      have := congrArg Neg.neg hz2
      simp only [neg_neg] at this
      rw [← this]; abel
    rw [h3, map_sub, map_sub, hJJ, hJJ]
    abel

theorem part4 {V : Type} (zero : V) (add sub : V → V → V) (neg : V → V) (br : V → V → V)
      (h1 : ∀ x : V, add x zero = x)
      (h2 : ∀ x : V, add zero x = x)
      (h3 : ∀ x y : V, add x y = add y x)
      (h4 : ∀ x y z : V, add (add x y) z = add x (add y z))
      (h5 : ∀ x : V, add x (neg x) = zero)
      (h6 : ∀ x y : V, sub x y = add x (neg y))
      (_h7 : ∀ x y : V, neg (add x y) = add (neg x) (neg y))
      (_h8 : ∀ x : V, neg (neg x) = x)
      (_hb1 : ∀ x y z : V, br (add x y) z = add (br x z) (br y z))
      (_hb2 : ∀ x y z : V, br x (add y z) = add (br x y) (br x z))
      (hb3 : ∀ x y : V, br (neg x) y = neg (br x y))
      (hb4 : ∀ x y : V, br x (neg y) = neg (br x y)) (z w : V × V) :
        nijenhuis (fun a b => (add a.1 b.1, add a.2 b.2))
          (fun a b => (sub a.1 b.1, sub a.2 b.2))
          (cplxBracket add sub br) (cplxI neg) z w = (zero, zero) := by
  letI iA : Add V := ⟨add⟩
  letI iZ : Zero V := ⟨zero⟩
  letI iN : Neg V := ⟨neg⟩
  letI iS : Sub V := ⟨sub⟩
  letI G : AddCommGroup V :=
    { add_assoc := h4, zero_add := h2,
      add_zero := h1, nsmul := nsmulRec, zsmul := zsmulRec,
      neg_add_cancel := fun a => (h3 _ _).trans (h5 a), add_comm := h3,
      sub_eq_add_neg := h6 }
  have ea : ∀ a b, add a b = a + b := fun _ _ => rfl
  have es : ∀ a b, sub a b = a - b := fun _ _ => rfl
  have en : ∀ a, neg a = -a := fun _ => rfl
  have ez : zero = 0 := rfl
  have hb3' : ∀ x y : V, br (-x) y = -br x y := hb3
  have hb4' : ∀ x y : V, br x (-y) = -br x y := hb4
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp only [nijenhuis, cplxBracket, cplxI]
  simp only [ea, es, en, ez]
  simp only [hb3', hb4', Prod.mk.injEq]
  constructor <;> abel

end X177w6C

namespace X177w6B

def brSu {R : Type} [CommRing R] (x y : Fin 8 → R) : Fin 8 → R :=
  ![(2) * (x 2 * y 3) + (-2) * (x 3 * y 2) + (2) * (x 4 * y 5) + (-2) * (x 5 * y 4),
    (2) * (x 4 * y 5) + (-2) * (x 5 * y 4) + (2) * (x 6 * y 7) + (-2) * (x 7 * y 6),
    (-2) * (x 0 * y 3) + (1) * (x 1 * y 3) + (2) * (x 3 * y 0) + (-1) * (x 3 * y 1) + (-1) * (x 4 * y 6) + (-1) * (x 5 * y 7) + (1) * (x 6 * y 4) + (1) * (x 7 * y 5),
    (2) * (x 0 * y 2) + (-1) * (x 1 * y 2) + (-2) * (x 2 * y 0) + (1) * (x 2 * y 1) + (1) * (x 4 * y 7) + (-1) * (x 5 * y 6) + (1) * (x 6 * y 5) + (-1) * (x 7 * y 4),
    (-1) * (x 0 * y 5) + (-1) * (x 1 * y 5) + (1) * (x 2 * y 6) + (-1) * (x 3 * y 7) + (1) * (x 5 * y 0) + (1) * (x 5 * y 1) + (-1) * (x 6 * y 2) + (1) * (x 7 * y 3),
    (1) * (x 0 * y 4) + (1) * (x 1 * y 4) + (1) * (x 2 * y 7) + (1) * (x 3 * y 6) + (-1) * (x 4 * y 0) + (-1) * (x 4 * y 1) + (-1) * (x 6 * y 3) + (-1) * (x 7 * y 2),
    (1) * (x 0 * y 7) + (-2) * (x 1 * y 7) + (-1) * (x 2 * y 4) + (-1) * (x 3 * y 5) + (1) * (x 4 * y 2) + (1) * (x 5 * y 3) + (-1) * (x 7 * y 0) + (2) * (x 7 * y 1),
    (-1) * (x 0 * y 6) + (2) * (x 1 * y 6) + (-1) * (x 2 * y 5) + (1) * (x 3 * y 4) + (-1) * (x 4 * y 3) + (1) * (x 5 * y 2) + (1) * (x 6 * y 0) + (-2) * (x 6 * y 1)]

def brSl {R : Type} [CommRing R] (x y : Fin 8 → R) : Fin 8 → R :=
  ![(-2) * (x 2 * y 3) + (2) * (x 3 * y 2) + (-1) * (x 4 * y 7) + (1) * (x 5 * y 6) + (-1) * (x 6 * y 5) + (1) * (x 7 * y 4),
    (1) * (x 4 * y 6) + (1) * (x 5 * y 7) + (-1) * (x 6 * y 4) + (-1) * (x 7 * y 5),
    (-2) * (x 0 * y 3) + (2) * (x 3 * y 0) + (1) * (x 4 * y 6) + (-1) * (x 5 * y 7) + (-1) * (x 6 * y 4) + (1) * (x 7 * y 5),
    (2) * (x 0 * y 2) + (-2) * (x 2 * y 0) + (1) * (x 4 * y 7) + (1) * (x 5 * y 6) + (-1) * (x 6 * y 5) + (-1) * (x 7 * y 4),
    (-1) * (x 0 * y 5) + (3) * (x 1 * y 4) + (1) * (x 2 * y 4) + (1) * (x 3 * y 5) + (-3) * (x 4 * y 1) + (-1) * (x 4 * y 2) + (1) * (x 5 * y 0) + (-1) * (x 5 * y 3),
    (1) * (x 0 * y 4) + (3) * (x 1 * y 5) + (-1) * (x 2 * y 5) + (1) * (x 3 * y 4) + (-1) * (x 4 * y 0) + (-1) * (x 4 * y 3) + (-3) * (x 5 * y 1) + (1) * (x 5 * y 2),
    (-1) * (x 0 * y 7) + (-3) * (x 1 * y 6) + (-1) * (x 2 * y 6) + (-1) * (x 3 * y 7) + (3) * (x 6 * y 1) + (1) * (x 6 * y 2) + (1) * (x 7 * y 0) + (1) * (x 7 * y 3),
    (1) * (x 0 * y 6) + (-3) * (x 1 * y 7) + (1) * (x 2 * y 7) + (-1) * (x 3 * y 6) + (-1) * (x 6 * y 0) + (1) * (x 6 * y 3) + (3) * (x 7 * y 1) + (-1) * (x 7 * y 2)]

theorem finSumR_eq {R : Type} [AddCommMonoid R] : ∀ (n : ℕ) (f : Fin n → R),
    finSumR 0 f = ∑ i, f i
  | 0, f => by simp [finSumR]
  | n + 1, f => by rw [finSumR, finSumR_eq n, Fin.sum_univ_castSucc]

theorem sb_eq {R : Type} [CommRing R] (c : Fin 8 → Fin 8 → Fin 8 → Int) (x y : Fin 8 → R) (k : Fin 8) :
    structBracket c x y k = ∑ i, ∑ j, x i * y j * (c i j k : R) := by
  simp only [structBracket, finSumR_eq]

theorem tabSu0 : (fun i j => su3Const i j 0) = fun i j =>
    ![![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![0,0,0,2,0,0,0,0],
      ![0,0,-2,0,0,0,0,0],
      ![0,0,0,0,0,2,0,0],
      ![0,0,0,0,-2,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0]] i j := by
  funext i j; revert i j; decide

theorem tabSu1 : (fun i j => su3Const i j 1) = fun i j =>
    ![![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,2,0,0],
      ![0,0,0,0,-2,0,0,0],
      ![0,0,0,0,0,0,0,2],
      ![0,0,0,0,0,0,-2,0]] i j := by
  funext i j; revert i j; decide

theorem tabSu2 : (fun i j => su3Const i j 2) = fun i j =>
    ![![0,0,0,-2,0,0,0,0],
      ![0,0,0,1,0,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![2,-1,0,0,0,0,0,0],
      ![0,0,0,0,0,0,-1,0],
      ![0,0,0,0,0,0,0,-1],
      ![0,0,0,0,1,0,0,0],
      ![0,0,0,0,0,1,0,0]] i j := by
  funext i j; revert i j; decide

theorem tabSu3 : (fun i j => su3Const i j 3) = fun i j =>
    ![![0,0,2,0,0,0,0,0],
      ![0,0,-1,0,0,0,0,0],
      ![-2,1,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,1],
      ![0,0,0,0,0,0,-1,0],
      ![0,0,0,0,0,1,0,0],
      ![0,0,0,0,-1,0,0,0]] i j := by
  funext i j; revert i j; decide

theorem tabSu4 : (fun i j => su3Const i j 4) = fun i j =>
    ![![0,0,0,0,0,-1,0,0],
      ![0,0,0,0,0,-1,0,0],
      ![0,0,0,0,0,0,1,0],
      ![0,0,0,0,0,0,0,-1],
      ![0,0,0,0,0,0,0,0],
      ![1,1,0,0,0,0,0,0],
      ![0,0,-1,0,0,0,0,0],
      ![0,0,0,1,0,0,0,0]] i j := by
  funext i j; revert i j; decide

theorem tabSu5 : (fun i j => su3Const i j 5) = fun i j =>
    ![![0,0,0,0,1,0,0,0],
      ![0,0,0,0,1,0,0,0],
      ![0,0,0,0,0,0,0,1],
      ![0,0,0,0,0,0,1,0],
      ![-1,-1,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![0,0,0,-1,0,0,0,0],
      ![0,0,-1,0,0,0,0,0]] i j := by
  funext i j; revert i j; decide

theorem tabSu6 : (fun i j => su3Const i j 6) = fun i j =>
    ![![0,0,0,0,0,0,0,1],
      ![0,0,0,0,0,0,0,-2],
      ![0,0,0,0,-1,0,0,0],
      ![0,0,0,0,0,-1,0,0],
      ![0,0,1,0,0,0,0,0],
      ![0,0,0,1,0,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![-1,2,0,0,0,0,0,0]] i j := by
  funext i j; revert i j; decide

theorem tabSu7 : (fun i j => su3Const i j 7) = fun i j =>
    ![![0,0,0,0,0,0,-1,0],
      ![0,0,0,0,0,0,2,0],
      ![0,0,0,0,0,-1,0,0],
      ![0,0,0,0,1,0,0,0],
      ![0,0,0,-1,0,0,0,0],
      ![0,0,1,0,0,0,0,0],
      ![1,-2,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0]] i j := by
  funext i j; revert i j; decide

theorem tabSl0 : (fun i j => sl3RConst i j 0) = fun i j =>
    ![![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![0,0,0,-2,0,0,0,0],
      ![0,0,2,0,0,0,0,0],
      ![0,0,0,0,0,0,0,-1],
      ![0,0,0,0,0,0,1,0],
      ![0,0,0,0,0,-1,0,0],
      ![0,0,0,0,1,0,0,0]] i j := by
  funext i j; revert i j; decide

theorem tabSl1 : (fun i j => sl3RConst i j 1) = fun i j =>
    ![![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,1,0],
      ![0,0,0,0,0,0,0,1],
      ![0,0,0,0,-1,0,0,0],
      ![0,0,0,0,0,-1,0,0]] i j := by
  funext i j; revert i j; decide

theorem tabSl2 : (fun i j => sl3RConst i j 2) = fun i j =>
    ![![0,0,0,-2,0,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![2,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,1,0],
      ![0,0,0,0,0,0,0,-1],
      ![0,0,0,0,-1,0,0,0],
      ![0,0,0,0,0,1,0,0]] i j := by
  funext i j; revert i j; decide

theorem tabSl3 : (fun i j => sl3RConst i j 3) = fun i j =>
    ![![0,0,2,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![-2,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,1],
      ![0,0,0,0,0,0,1,0],
      ![0,0,0,0,0,-1,0,0],
      ![0,0,0,0,-1,0,0,0]] i j := by
  funext i j; revert i j; decide

theorem tabSl4 : (fun i j => sl3RConst i j 4) = fun i j =>
    ![![0,0,0,0,0,-1,0,0],
      ![0,0,0,0,3,0,0,0],
      ![0,0,0,0,1,0,0,0],
      ![0,0,0,0,0,1,0,0],
      ![0,-3,-1,0,0,0,0,0],
      ![1,0,0,-1,0,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0]] i j := by
  funext i j; revert i j; decide

theorem tabSl5 : (fun i j => sl3RConst i j 5) = fun i j =>
    ![![0,0,0,0,1,0,0,0],
      ![0,0,0,0,0,3,0,0],
      ![0,0,0,0,0,-1,0,0],
      ![0,0,0,0,1,0,0,0],
      ![-1,0,0,-1,0,0,0,0],
      ![0,-3,1,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0]] i j := by
  funext i j; revert i j; decide

theorem tabSl6 : (fun i j => sl3RConst i j 6) = fun i j =>
    ![![0,0,0,0,0,0,0,-1],
      ![0,0,0,0,0,0,-3,0],
      ![0,0,0,0,0,0,-1,0],
      ![0,0,0,0,0,0,0,-1],
      ![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![0,3,1,0,0,0,0,0],
      ![1,0,0,1,0,0,0,0]] i j := by
  funext i j; revert i j; decide

theorem tabSl7 : (fun i j => sl3RConst i j 7) = fun i j =>
    ![![0,0,0,0,0,0,1,0],
      ![0,0,0,0,0,0,0,-3],
      ![0,0,0,0,0,0,0,1],
      ![0,0,0,0,0,0,-1,0],
      ![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0],
      ![-1,0,0,1,0,0,0,0],
      ![0,3,-1,0,0,0,0,0]] i j := by
  funext i j; revert i j; decide

theorem sbSu0 {R : Type} [CommRing R] (x y : Fin 8 → R) :
    structBracket su3Const x y 0 = brSu x y 0 := by
  rw [sb_eq]
  simp only [fun i j => congrFun (congrFun tabSu0 i) j]
  simp [Fin.sum_univ_eight, brSu] <;> ring

theorem sbSu1 {R : Type} [CommRing R] (x y : Fin 8 → R) :
    structBracket su3Const x y 1 = brSu x y 1 := by
  rw [sb_eq]
  simp only [fun i j => congrFun (congrFun tabSu1 i) j]
  simp [Fin.sum_univ_eight, brSu] <;> ring

theorem sbSu2 {R : Type} [CommRing R] (x y : Fin 8 → R) :
    structBracket su3Const x y 2 = brSu x y 2 := by
  rw [sb_eq]
  simp only [fun i j => congrFun (congrFun tabSu2 i) j]
  simp [Fin.sum_univ_eight, brSu] <;> ring

theorem sbSu3 {R : Type} [CommRing R] (x y : Fin 8 → R) :
    structBracket su3Const x y 3 = brSu x y 3 := by
  rw [sb_eq]
  simp only [fun i j => congrFun (congrFun tabSu3 i) j]
  simp [Fin.sum_univ_eight, brSu] <;> ring

theorem sbSu4 {R : Type} [CommRing R] (x y : Fin 8 → R) :
    structBracket su3Const x y 4 = brSu x y 4 := by
  rw [sb_eq]
  simp only [fun i j => congrFun (congrFun tabSu4 i) j]
  simp [Fin.sum_univ_eight, brSu] <;> ring

theorem sbSu5 {R : Type} [CommRing R] (x y : Fin 8 → R) :
    structBracket su3Const x y 5 = brSu x y 5 := by
  rw [sb_eq]
  simp only [fun i j => congrFun (congrFun tabSu5 i) j]
  simp [Fin.sum_univ_eight, brSu] <;> ring

theorem sbSu6 {R : Type} [CommRing R] (x y : Fin 8 → R) :
    structBracket su3Const x y 6 = brSu x y 6 := by
  rw [sb_eq]
  simp only [fun i j => congrFun (congrFun tabSu6 i) j]
  simp [Fin.sum_univ_eight, brSu] <;> ring

theorem sbSu7 {R : Type} [CommRing R] (x y : Fin 8 → R) :
    structBracket su3Const x y 7 = brSu x y 7 := by
  rw [sb_eq]
  simp only [fun i j => congrFun (congrFun tabSu7 i) j]
  simp [Fin.sum_univ_eight, brSu] <;> ring

theorem sb_Su {R : Type} [CommRing R] (x y : Fin 8 → R) :
    structBracket su3Const x y = brSu x y := by
  funext k
  fin_cases k
  · exact sbSu0 x y
  · exact sbSu1 x y
  · exact sbSu2 x y
  · exact sbSu3 x y
  · exact sbSu4 x y
  · exact sbSu5 x y
  · exact sbSu6 x y
  · exact sbSu7 x y

theorem sbSl0 {R : Type} [CommRing R] (x y : Fin 8 → R) :
    structBracket sl3RConst x y 0 = brSl x y 0 := by
  rw [sb_eq]
  simp only [fun i j => congrFun (congrFun tabSl0 i) j]
  simp [Fin.sum_univ_eight, brSl] <;> ring

theorem sbSl1 {R : Type} [CommRing R] (x y : Fin 8 → R) :
    structBracket sl3RConst x y 1 = brSl x y 1 := by
  rw [sb_eq]
  simp only [fun i j => congrFun (congrFun tabSl1 i) j]
  simp [Fin.sum_univ_eight, brSl] <;> ring

theorem sbSl2 {R : Type} [CommRing R] (x y : Fin 8 → R) :
    structBracket sl3RConst x y 2 = brSl x y 2 := by
  rw [sb_eq]
  simp only [fun i j => congrFun (congrFun tabSl2 i) j]
  simp [Fin.sum_univ_eight, brSl] <;> ring

theorem sbSl3 {R : Type} [CommRing R] (x y : Fin 8 → R) :
    structBracket sl3RConst x y 3 = brSl x y 3 := by
  rw [sb_eq]
  simp only [fun i j => congrFun (congrFun tabSl3 i) j]
  simp [Fin.sum_univ_eight, brSl] <;> ring

theorem sbSl4 {R : Type} [CommRing R] (x y : Fin 8 → R) :
    structBracket sl3RConst x y 4 = brSl x y 4 := by
  rw [sb_eq]
  simp only [fun i j => congrFun (congrFun tabSl4 i) j]
  simp [Fin.sum_univ_eight, brSl] <;> ring

theorem sbSl5 {R : Type} [CommRing R] (x y : Fin 8 → R) :
    structBracket sl3RConst x y 5 = brSl x y 5 := by
  rw [sb_eq]
  simp only [fun i j => congrFun (congrFun tabSl5 i) j]
  simp [Fin.sum_univ_eight, brSl] <;> ring

theorem sbSl6 {R : Type} [CommRing R] (x y : Fin 8 → R) :
    structBracket sl3RConst x y 6 = brSl x y 6 := by
  rw [sb_eq]
  simp only [fun i j => congrFun (congrFun tabSl6 i) j]
  simp [Fin.sum_univ_eight, brSl] <;> ring

theorem sbSl7 {R : Type} [CommRing R] (x y : Fin 8 → R) :
    structBracket sl3RConst x y 7 = brSl x y 7 := by
  rw [sb_eq]
  simp only [fun i j => congrFun (congrFun tabSl7 i) j]
  simp [Fin.sum_univ_eight, brSl] <;> ring

theorem sb_Sl {R : Type} [CommRing R] (x y : Fin 8 → R) :
    structBracket sl3RConst x y = brSl x y := by
  funext k
  fin_cases k
  · exact sbSl0 x y
  · exact sbSl1 x y
  · exact sbSl2 x y
  · exact sbSl3 x y
  · exact sbSl4 x y
  · exact sbSl5 x y
  · exact sbSl6 x y
  · exact sbSl7 x y

theorem pj {R : Type} [CommRing R] (x : Fin 8 → R) :
    pairComplexJ x = ![-x 1, x 0, -x 3, x 2, -x 5, x 4, -x 7, x 6] := by
  funext k
  fin_cases k <;> rfl


theorem antiSu {R : Type} [CommRing R] (x y : Fin 8 → R) (k : Fin 8) :
    structBracket su3Const x y k + structBracket su3Const y x k = 0 := by
  simp only [sb_Su]
  fin_cases k <;> simp [brSu] <;> ring

set_option maxHeartbeats 1000000 in
theorem jacSu {R : Type} [CommRing R] (x y z : Fin 8 → R) (k : Fin 8) :
    structBracket su3Const (structBracket su3Const x y) z k +
        structBracket su3Const (structBracket su3Const y z) x k +
        structBracket su3Const (structBracket su3Const z x) y k = 0 := by
  simp only [sb_Su]
  fin_cases k <;> simp [brSu] <;> ring

set_option maxHeartbeats 1000000 in
theorem nijSu {R : Type} [CommRing R] (x y : Fin 8 → R) (k : Fin 8) :
    nijenhuis (fun u v i => u i + v i) (fun u v i => u i - v i)
        (structBracket su3Const) pairComplexJ x y k = 0 := by
  simp only [sb_Su, pj, nijenhuis]
  fin_cases k <;> simp [brSu] <;> ring

theorem antiSl {R : Type} [CommRing R] (x y : Fin 8 → R) (k : Fin 8) :
    structBracket sl3RConst x y k + structBracket sl3RConst y x k = 0 := by
  simp only [sb_Sl]
  fin_cases k <;> simp [brSl] <;> ring

set_option maxHeartbeats 1000000 in
theorem jacSl {R : Type} [CommRing R] (x y z : Fin 8 → R) (k : Fin 8) :
    structBracket sl3RConst (structBracket sl3RConst x y) z k +
        structBracket sl3RConst (structBracket sl3RConst y z) x k +
        structBracket sl3RConst (structBracket sl3RConst z x) y k = 0 := by
  simp only [sb_Sl]
  fin_cases k <;> simp [brSl] <;> ring

set_option maxHeartbeats 1000000 in
theorem nijSl {R : Type} [CommRing R] (x y : Fin 8 → R) (k : Fin 8) :
    nijenhuis (fun u v i => u i + v i) (fun u v i => u i - v i)
        (structBracket sl3RConst) pairComplexJ x y k = 0 := by
  simp only [sb_Sl, pj, nijenhuis]
  fin_cases k <;> simp [brSl] <;> ring

theorem jj {R : Type} [CommRing R] (x : Fin 8 → R) (k : Fin 8) :
    pairComplexJ (pairComplexJ x) k = -x k := by
  simp only [pj]
  fin_cases k <;> simp

end X177w6B

theorem OMA.solution : type_of% @OMA.S_mo_354012.main := by
  refine ⟨?_, X177w6C.parSL, X177w6C.parSO, X177w6C.parSp, ?_, ?_, ?_, ?_⟩
  · intro F _ hF d J ha hs hj
    exact X177w6C.evenDim hF d J ha hs hj
  · intro V zero add sub neg br J
    exact X177w6C.part3 zero add sub neg br J
  · intro V zero add sub neg br
    exact X177w6C.part4 zero add sub neg br
  · intro R _ x y z
    exact ⟨X177w6B.antiSu x y, X177w6B.jacSu x y z, X177w6B.jj x, X177w6B.nijSu x y⟩
  · intro R _ x y z
    exact ⟨X177w6B.antiSl x y, X177w6B.jacSl x y z, X177w6B.jj x, X177w6B.nijSl x y⟩
