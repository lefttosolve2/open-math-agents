import OMAReductions.R_mo_316985_R1
import Mathlib

/-!
mo-316985, even n (S1b). For `n = 2j + 2`, `s = 2j + 1`, `k = j + 1`:
* vertices `0, …, s - 1` and `∞ = s`; the round-robin 1-factorization of `K_n` has the matchings
  `σ_r` (`r < s`): `x ↦ 2r - x (mod s)` for finite `x ≠ r`, `r ↔ ∞`;
* `M σ φ` is the matrix with entry `φ x` at `(x, σ x)` and `0` elsewhere;
* the family is `D_t = M id (ζ^(t x))` (`t < n`, `ζ = e^(2πi/n)`) and
  `U_{r,t} = M σ_r (η^(t e_r(x)))` (`r < s`, `t < k`, `η = e^(2πi/k)`), where `e_r(x) < k` indexes the
  edge of `σ_r` through `x`. Each is unitary and symmetric, and they are pairwise trace-orthogonal
  (different supports, or a vanishing geometric sum).
-/

namespace OMA.S1b_mo_316985

open Matrix

/-! ### Generic phased involution matrices -/

def M {n : ℕ} (σ : Fin n → Fin n) (φ : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun x y => if y = σ x then φ x else 0

theorem M_unitary {n : ℕ} (σ : Fin n → Fin n) (φ : Fin n → ℂ) (hσ : ∀ x, σ (σ x) = x)
    (hφ : ∀ x, φ x * star (φ x) = 1) : M σ φ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext x z
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ x)]
  · simp only [M, Matrix.star_apply, Matrix.one_apply]
    by_cases hxz : x = z
    · subst hxz
      simpa using hφ x
    · have hne : σ x ≠ σ z := fun h => hxz (by rw [← hσ x, h, hσ z])
      simp [hne, hxz]
  · intro y _ hy
    simp [M, Matrix.star_apply, hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem M_symm {n : ℕ} (σ : Fin n → Fin n) (φ : Fin n → ℂ) (hσ : ∀ x, σ (σ x) = x)
    (hφ : ∀ x, φ (σ x) = φ x) : (M σ φ).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, M]
  by_cases h : y = σ x
  · have h' : x = σ y := by rw [h, hσ x]
    rw [if_pos h', if_pos h, h, hφ x]
  · have h' : ¬ x = σ y := fun h' => h (by rw [h', hσ y])
    rw [if_neg h', if_neg h]

theorem M_trace {n : ℕ} (σ τ : Fin n → Fin n) (φ ψ : Fin n → ℂ) :
    Matrix.trace (M σ φ * (M τ ψ).conjTranspose) =
      ∑ x, if σ x = τ x then φ x * star (ψ x) else 0 := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro x _
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, M]
  rw [Finset.sum_eq_single (σ x)]
  · by_cases h : σ x = τ x
    · simp [h]
    · simp [h]
  · intro y _ hy
    simp [hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### Roots of unity -/

theorem root_norm_mul {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : N ≠ 0) (a : ℕ) :
    ζ ^ a * star (ζ ^ a) = 1 := by
  have h1 : ‖ζ ^ a‖ = 1 := by rw [norm_pow, hζ.norm'_eq_one hN, one_pow]
  have h2 := Complex.mul_conj (ζ ^ a)
  rw [Complex.normSq_eq_norm_sq, h1] at h2
  simpa using h2

theorem root_conj_mul {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : N ≠ 0) :
    ζ * star ζ = 1 := by
  simpa using root_norm_mul hζ hN 1

theorem root_pow_mul (ζ : ℂ) (t t' a : ℕ) :
    ζ ^ (t * a) * star (ζ ^ (t' * a)) = (ζ ^ t * star ζ ^ t') ^ a := by
  rw [star_pow, mul_pow, ← pow_mul, ← pow_mul]

theorem root_geom_zero {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : N ≠ 0) {t t' : ℕ}
    (ht : t < N) (ht' : t' < N) (htt : t ≠ t') :
    ∑ x ∈ Finset.range N, (ζ ^ t * star ζ ^ t') ^ x = 0 := by
  have hc := root_conj_mul hζ hN
  set w := ζ ^ t * star ζ ^ t' with hw
  have hwN : w ^ N = 1 := by
    rw [hw, mul_pow, ← pow_mul, ← pow_mul, mul_comm t N, mul_comm t' N, pow_mul, pow_mul,
      ← star_pow, hζ.pow_eq_one, star_one, one_pow, one_pow, one_mul]
  have hw1 : w ≠ 1 := by
    rcases Nat.lt_or_gt_of_ne htt with hlt | hgt
    · have e : w = star (ζ ^ (t' - t)) := by
        rw [hw, star_pow]
        have : t' = t + (t' - t) := by omega
        conv_lhs => rw [this, pow_add]
        rw [← mul_assoc, ← mul_pow, hc, one_pow, one_mul]
      rw [e]
      intro h
      have h' : ζ ^ (t' - t) = 1 := by simpa using congrArg star h
      exact hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega) h'
    · have e : w = ζ ^ (t - t') := by
        rw [hw]
        have : t = (t - t') + t' := by omega
        conv_lhs => rw [this, pow_add]
        rw [mul_assoc, ← mul_pow, hc, one_pow, mul_one]
      rw [e]
      exact hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  rw [geom_sum_eq hw1, hwN, sub_self, zero_div]


/-! ### The round-robin matchings on `Fin (s + 1)`, `s = 2j + 1` (all arithmetic by cases) -/

theorem mod_two (x s : ℕ) (hs : 0 < s) (hx : x < 2 * s) :
    x % s = if x < s then x else x - s := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- `2r - x mod s` for `x < s`, `r < s`. -/
def mN (s r x : ℕ) : ℕ :=
  if 2 * r + s - x < s then 2 * r + s - x else if 2 * r < x + s then 2 * r - x else 2 * r - x - s

/-- The matching `σ_r` on values `0, …, s` (`s` is `∞`). -/
def sN (s r x : ℕ) : ℕ := if x = s then r else if x = r then s else mN s r x

/-- `x - r mod s` for `x < s`, `r < s`. -/
def dN (s r x : ℕ) : ℕ := if x < r then x + s - r else x - r

/-- The edge index `e_r(x) < j + 1`. -/
def eN (j r x : ℕ) : ℕ :=
  if x = 2 * j + 1 then 0 else
    if dN (2 * j + 1) r x < j + 1 then dN (2 * j + 1) r x else (2 * j + 1) - dN (2 * j + 1) r x

theorem sN_lt (j r x : ℕ) (hr : r < 2 * j + 1) (hx : x < 2 * j + 2) : sN (2 * j + 1) r x < 2 * j + 2 := by
  unfold sN mN
  split_ifs <;> omega

theorem sN_invol (j r x : ℕ) (hr : r < 2 * j + 1) (hx : x < 2 * j + 2) :
    sN (2 * j + 1) r (sN (2 * j + 1) r x) = x := by
  unfold sN mN
  split_ifs <;> omega

theorem sN_ne_self (j r x : ℕ) (hr : r < 2 * j + 1) (hx : x < 2 * j + 2) :
    sN (2 * j + 1) r x ≠ x := by
  unfold sN mN
  split_ifs <;> omega

theorem sN_ne (j r r' x : ℕ) (hr : r < 2 * j + 1) (hr' : r' < 2 * j + 1) (hrr : r ≠ r')
    (hx : x < 2 * j + 2) : sN (2 * j + 1) r x ≠ sN (2 * j + 1) r' x := by
  unfold sN mN
  split_ifs <;> omega

theorem eN_sN (j r x : ℕ) (hr : r < 2 * j + 1) (hx : x < 2 * j + 2) :
    eN j r (sN (2 * j + 1) r x) = eN j r x := by
  unfold eN sN mN dN
  split_ifs <;> omega

/-- Each edge index is hit exactly twice. -/
theorem sum_eN (j r : ℕ) (hr : r < 2 * j + 1) (g : ℕ → ℂ) :
    ∑ x : Fin (2 * j + 2), g (eN j r x.val) = 2 * ∑ e ∈ Finset.range (j + 1), g e := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hlast : eN j r (2 * j + 1) = 0 := by simp [eN]
  rw [hlast]
  have hne : NeZero (2 * j + 1) := ⟨by omega⟩
  let rr : Fin (2 * j + 1) := ⟨r, hr⟩
  let F : Fin (2 * j + 1) → ℂ := fun d => g (if d.val < j + 1 then d.val else (2 * j + 1) - d.val)
  have hshift : ∑ y : Fin (2 * j + 1), g (eN j r y.val) = ∑ d : Fin (2 * j + 1), F d := by
    rw [← Equiv.sum_comp (Equiv.subRight rr) F]
    apply Finset.sum_congr rfl
    intro y _
    have hy := y.isLt
    have hsub : ((Equiv.subRight rr y : Fin (2 * j + 1)) : ℕ) = dN (2 * j + 1) r y.val := by
      simp only [Equiv.subRight_apply, Fin.val_sub, rr]
      rw [mod_two _ _ (by omega) (by omega)]
      unfold dN
      split_ifs <;> omega
    simp only [F, hsub]
    congr 1
    unfold eN
    simp only [show y.val ≠ 2 * j + 1 by omega, if_false]
  rw [hshift, Fin.sum_univ_eq_sum_range (fun d => g (if d < j + 1 then d else (2 * j + 1) - d))]
  rw [show 2 * j + 1 = (j + 1) + j by ring, Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range (j + 1), g (if x < j + 1 then x else (j + 1 + j) - x) =
      ∑ x ∈ Finset.range (j + 1), g x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    rw [if_pos hx]
  have h2 : ∑ x ∈ Finset.range j, g (if j + 1 + x < j + 1 then j + 1 + x else (j + 1 + j) - (j + 1 + x)) =
      ∑ x ∈ Finset.range j, g (x + 1) := by
    rw [← Finset.sum_range_reflect (fun x => g (x + 1)) j]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    rw [if_neg (by omega)]
    congr 1
    omega
  rw [h1, h2, Finset.sum_range_succ' g j]
  ring

end OMA.S1b_mo_316985

/-!
mo-316985 framework (S1b): a family of `(n+1).choose 2` symmetric unitary `n × n` matrices that are
pairwise trace-orthogonal is linearly independent and spans exactly the symmetric matrices.
Linear independence: apply `A ↦ trace (A * (U j)ᴴ)`. Spanning: the span lies in the symmetric
submodule, whose dimension is at most `card (Sym2 (Fin n)) = (n+1).choose 2` (restrict a symmetric
matrix to unordered pairs), and the span has that dimension.
-/

namespace OMA.S1b_mo_316985

open Matrix

/-- The symmetric matrices as a submodule. -/
def symSub (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | A.IsSymm}
  add_mem' := fun ha hb => Matrix.IsSymm.add ha hb
  zero_mem' := Matrix.isSymm_zero
  smul_mem' := fun c _ ha => Matrix.IsSymm.smul ha c

/-- Restriction of a symmetric matrix to unordered pairs. -/
def toSym2 (n : ℕ) : symSub n →ₗ[ℂ] (Sym2 (Fin n) → ℂ) where
  toFun A := fun z => Sym2.lift ⟨fun x y => A.1 x y, fun x y => by
    have h : A.1.IsSymm := A.2
    exact (h.apply x y).symm⟩ z
  map_add' A B := by
    funext z
    induction z using Sym2.ind with
    | h x y => simp [Sym2.lift_mk]
  map_smul' c A := by
    funext z
    induction z using Sym2.ind with
    | h x y => simp [Sym2.lift_mk]

theorem toSym2_injective (n : ℕ) : Function.Injective (toSym2 n) := by
  intro A B h
  apply Subtype.ext
  funext x y
  have := congrFun h s(x, y)
  simpa [toSym2, Sym2.lift_mk] using this

theorem finrank_symSub_le (n : ℕ) : Module.finrank ℂ (symSub n) ≤ (n + 1).choose 2 := by
  have h := LinearMap.finrank_le_finrank_of_injective (toSym2_injective n)
  rw [Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin] at h
  exact h

theorem framework (n : ℕ) (U : Fin ((n + 1).choose 2) → Matrix (Fin n) (Fin n) ℂ)
    (hn : 0 < n)
    (hu : ∀ i, U i ∈ Matrix.unitaryGroup (Fin n) ℂ) (hs : ∀ i, (U i).IsSymm)
    (ho : ∀ i j, i ≠ j → Matrix.trace (U i * (U j).conjTranspose) = 0) :
    LinearIndependent ℂ U ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.IsSymm ↔ A ∈ Submodule.span ℂ (Set.range U) := by
  have hself : ∀ j, Matrix.trace (U j * (U j).conjTranspose) = (n : ℂ) := by
    intro j
    have h1 : U j * star (U j) = 1 := (Matrix.mem_unitaryGroup_iff).1 (hu j)
    have h2 : U j * (U j).conjTranspose = 1 := h1
    rw [h2, Matrix.trace_one, Fintype.card_fin]
  have hli : LinearIndependent ℂ U := by
    rw [linearIndependent_iff']
    intro s g hsum j hj
    have h := congrArg (fun A => Matrix.trace (A * (U j).conjTranspose)) hsum
    simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
      Matrix.zero_mul, Matrix.trace_zero, smul_eq_mul] at h
    rw [Finset.sum_eq_single j (fun i _ hij => by rw [ho i j hij, mul_zero])
      (fun hjs => absurd hj hjs), hself j] at h
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    exact (mul_eq_zero.1 h).resolve_right hn'
  refine ⟨hli, ?_⟩
  have hle : Submodule.span ℂ (Set.range U) ≤ symSub n := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hs i
  have heq : Submodule.span ℂ (Set.range U) = symSub n := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [finrank_span_eq_card hli, Fintype.card_fin]
    exact finrank_symSub_le n
  intro A
  rw [heq]
  rfl

end OMA.S1b_mo_316985

/-! ### The family for `n = 2j + 2` -/

namespace OMA.S1b_mo_316985

open Matrix

noncomputable def zeta (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

theorem zeta_prim (N : ℕ) (hN : N ≠ 0) : IsPrimitiveRoot (zeta N) N :=
  Complex.isPrimitiveRoot_exp N hN

def sF (j : ℕ) (r : Fin (2 * j + 1)) (x : Fin (2 * j + 2)) : Fin (2 * j + 2) :=
  ⟨sN (2 * j + 1) r.val x.val, sN_lt j r.val x.val r.isLt x.isLt⟩

theorem sF_invol (j : ℕ) (r : Fin (2 * j + 1)) (x : Fin (2 * j + 2)) : sF j r (sF j r x) = x :=
  Fin.ext (sN_invol j r.val x.val r.isLt x.isLt)

noncomputable def V (j : ℕ) : Fin (2 * j + 2) ⊕ (Fin (2 * j + 1) × Fin (j + 1)) →
    Matrix (Fin (2 * j + 2)) (Fin (2 * j + 2)) ℂ
  | Sum.inl t => M id (fun x => zeta (2 * j + 2) ^ (t.val * x.val))
  | Sum.inr p => M (sF j p.1) (fun x => zeta (j + 1) ^ (p.2.val * eN j p.1.val x.val))

theorem V_unitary (j : ℕ) (a) : V j a ∈ Matrix.unitaryGroup (Fin (2 * j + 2)) ℂ := by
  rcases a with t | p
  · exact M_unitary _ _ (fun x => rfl)
      (fun x => root_norm_mul (zeta_prim (2 * j + 2) (by omega)) (by omega) _)
  · exact M_unitary _ _ (sF_invol j p.1)
      (fun x => root_norm_mul (zeta_prim (j + 1) (by omega)) (by omega) _)

theorem V_symm (j : ℕ) (a) : (V j a).IsSymm := by
  rcases a with t | p
  · exact M_symm _ _ (fun x => rfl) (fun x => rfl)
  · refine M_symm _ _ (sF_invol j p.1) (fun x => ?_)
    show zeta (j + 1) ^ (p.2.val * eN j p.1.val (sN (2 * j + 1) p.1.val x.val)) = _
    rw [eN_sN j p.1.val x.val p.1.isLt x.isLt]

theorem V_orth (j : ℕ) (a b) (hab : a ≠ b) :
    Matrix.trace (V j a * (V j b).conjTranspose) = 0 := by
  rcases a with t | ⟨r, t⟩ <;> rcases b with t' | ⟨r', t'⟩
  · have htt : t.val ≠ t'.val := fun h => hab (by rw [Fin.ext h])
    simp only [V]
    rw [M_trace]
    simp only [id, if_true]
    have e : ∀ x : Fin (2 * j + 2), zeta (2 * j + 2) ^ (t.val * x.val) *
        star (zeta (2 * j + 2) ^ (t'.val * x.val)) =
        (zeta (2 * j + 2) ^ t.val * star (zeta (2 * j + 2)) ^ t'.val) ^ x.val :=
      fun x => root_pow_mul _ _ _ _
    simp only [e]
    rw [Fin.sum_univ_eq_sum_range (fun x => (zeta (2 * j + 2) ^ t.val *
      star (zeta (2 * j + 2)) ^ t'.val) ^ x) (2 * j + 2)]
    exact root_geom_zero (zeta_prim _ (by omega)) (by omega) t.isLt t'.isLt htt
  · simp only [V]
    rw [M_trace]
    apply Finset.sum_eq_zero
    intro x _
    have hne : sF j r' x ≠ x := fun h =>
      sN_ne_self j r'.val x.val r'.isLt x.isLt (congrArg Fin.val h)
    rw [if_neg (fun h => hne (by simpa using h.symm))]
  · simp only [V]
    rw [M_trace]
    apply Finset.sum_eq_zero
    intro x _
    have hne : sF j r x ≠ x := fun h =>
      sN_ne_self j r.val x.val r.isLt x.isLt (congrArg Fin.val h)
    rw [if_neg (fun h => hne (by simpa using h))]
  · simp only [V]
    rw [M_trace]
    by_cases hrr : r = r'
    · subst hrr
      have htt : t.val ≠ t'.val := fun h => hab (by rw [Fin.ext h])
      simp only [if_true]
      have e : ∀ x : Fin (2 * j + 2), zeta (j + 1) ^ (t.val * eN j r.val x.val) *
          star (zeta (j + 1) ^ (t'.val * eN j r.val x.val)) =
          (zeta (j + 1) ^ t.val * star (zeta (j + 1)) ^ t'.val) ^ eN j r.val x.val :=
        fun x => root_pow_mul _ _ _ _
      simp only [e]
      rw [sum_eN j r.val r.isLt (fun e => (zeta (j + 1) ^ t.val * star (zeta (j + 1)) ^ t'.val) ^ e),
        root_geom_zero (zeta_prim _ (by omega)) (by omega) t.isLt t'.isLt htt, mul_zero]
    · apply Finset.sum_eq_zero
      intro x _
      have hv : r.val ≠ r'.val := fun h => hrr (Fin.ext h)
      have hne : sF j r x ≠ sF j r' x := fun h =>
        sN_ne j r.val r'.val x.val r.isLt r'.isLt hv x.isLt (congrArg Fin.val h)
      rw [if_neg hne]

theorem card_index (j : ℕ) :
    Fintype.card (Fin (2 * j + 2) ⊕ (Fin (2 * j + 1) × Fin (j + 1))) = (2 * j + 2 + 1).choose 2 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    Nat.choose_two_right]
  have e : (2 * j + 2 + 1) * (2 * j + 2 + 1 - 1) = 2 * ((2 * j + 2) + (2 * j + 1) * (j + 1)) := by
    rw [show 2 * j + 2 + 1 - 1 = 2 * j + 2 by omega]
    ring
  rw [e, Nat.mul_div_cancel_left _ (by norm_num)]

theorem even_case (j : ℕ) :
    ∃ U : Fin ((2 * j + 2 + 1).choose 2) → Matrix (Fin (2 * j + 2)) (Fin (2 * j + 2)) ℂ,
      (∀ i, U i ∈ Matrix.unitaryGroup (Fin (2 * j + 2)) ℂ) ∧
      LinearIndependent ℂ U ∧
      (∀ A : Matrix (Fin (2 * j + 2)) (Fin (2 * j + 2)) ℂ,
        A.IsSymm ↔ A ∈ Submodule.span ℂ (Set.range U)) ∧
      ∀ i k, i ≠ k → Matrix.trace (U i * (U k).conjTranspose) = 0 := by
  let e := Fintype.equivFinOfCardEq (card_index j)
  let U := fun i => V j (e.symm i)
  have hu : ∀ i, U i ∈ Matrix.unitaryGroup (Fin (2 * j + 2)) ℂ := fun i => V_unitary j _
  have hs : ∀ i, (U i).IsSymm := fun i => V_symm j _
  have ho : ∀ i k, i ≠ k → Matrix.trace (U i * (U k).conjTranspose) = 0 :=
    fun i k hik => V_orth j _ _ (fun h => hik (e.symm.injective h))
  obtain ⟨hli, hspan⟩ := framework (2 * j + 2) U (by omega) hu hs ho
  exact ⟨U, hu, hli, hspan, ho⟩

end OMA.S1b_mo_316985

theorem OMA.solution : OMA.R_mo_316985_R1.H1 := by
  intro n hn hev
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 2 := ⟨n / 2 - 1, by omega⟩
  exact OMA.S1b_mo_316985.even_case j

