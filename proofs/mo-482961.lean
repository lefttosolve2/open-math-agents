import OMAStatements.S_mo_482961

open Filter Topology
open OMA.S_mo_482961

namespace OMA.X_mo_482961

variable {E : Type} [AddCommGroup E] [Module ℂ E]

noncomputable def Q (C : InnerProductSpace.Core ℂ E) (x : E) : ℝ := RCLike.re (C.inner x x)

theorem Q_nonneg (C : InnerProductSpace.Core ℂ E) (x : E) : 0 ≤ Q C x := C.re_inner_nonneg x

theorem nrm_sq (C : InnerProductSpace.Core ℂ E) (x : E) : nrm C x ^ 2 = Q C x :=
  Real.sq_sqrt (Q_nonneg C x)

theorem re_symm (C : InnerProductSpace.Core ℂ E) (x y : E) :
    RCLike.re (C.inner y x) = RCLike.re (C.inner x y) := by
  rw [← C.conj_inner_symm x y, RCLike.conj_re]

theorem sub_left (C : InnerProductSpace.Core ℂ E) (x y z : E) :
    C.inner (x - y) z = C.inner x z - C.inner y z := by
  rw [sub_eq_add_neg, C.add_left, ← neg_one_smul ℂ y, C.smul_left]
  simp [sub_eq_add_neg]

theorem sub_right (C : InnerProductSpace.Core ℂ E) (x y z : E) :
    C.inner z (x - y) = C.inner z x - C.inner z y := by
  rw [← C.conj_inner_symm, sub_left, map_sub, C.conj_inner_symm, C.conj_inner_symm]

theorem Q_sub (C : InnerProductSpace.Core ℂ E) (x y : E) :
    Q C (x - y) = Q C x - 2 * RCLike.re (C.inner x y) + Q C y := by
  unfold Q
  rw [sub_left, sub_right, sub_right]
  simp only [map_sub]
  rw [re_symm C x y]
  ring

theorem Q_add (C : InnerProductSpace.Core ℂ E) (x y : E) :
    Q C (x + y) = Q C x + 2 * RCLike.re (C.inner x y) + Q C y := by
  have h := Q_sub C x (-y)
  rw [sub_neg_eq_add] at h
  rw [h]
  have h1 : C.inner x (-y) = - C.inner x y := by
    rw [← C.conj_inner_symm, show -y = (-1 : ℂ) • y by simp, C.smul_left, map_mul,
      C.conj_inner_symm]
    simp
  have h2 : Q C (-y) = Q C y := by
    unfold Q
    rw [show -y = (-1 : ℂ) • y by simp, C.smul_left, ← C.conj_inner_symm y ((-1 : ℂ) • y),
      C.smul_left]
    simp
  rw [h1, h2, map_neg]; ring

theorem cs (C : InnerProductSpace.Core ℂ E) (x y : E) :
    ‖C.inner x y‖ ^ 2 ≤ Q C x * Q C y := by
  let _ := C
  have := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) x y
  have hsym : ‖C.inner y x‖ = ‖C.inner x y‖ := by
    rw [← C.conj_inner_symm x y, RCLike.norm_conj]
  change ‖C.inner x y‖ * ‖C.inner y x‖ ≤ Q C x * Q C y at this
  rw [hsym] at this
  nlinarith [this]

end OMA.X_mo_482961

open OMA.X_mo_482961 in
theorem OMA.solution : type_of% @OMA.S_mo_482961.main := by
  intro X H c cn k kn ε _ _ hkn heqv hε hεt z w
  obtain ⟨a, b, ha, hb, hab⟩ := heqv 0
  set δ : ℕ → ℝ := fun n => |ε n| / a ^ 2 with hδ
  have hδt : Tendsto δ atTop (𝓝 0) := by
    have := (hεt.abs).div_const (a ^ 2)
    simpa [hδ] using this
  have hδ0 : ∀ n, 0 ≤ δ n := fun n => by simp only [hδ]; positivity
  have hcomp : ∀ n x, |Q (cn n) x - Q (cn 0) x| ≤ δ n * Q (cn 0) x := by
    intro n x
    have h1 := hε n x
    simp only [nrm_sq] at h1
    have h2 : a * nrm c x ≤ nrm (cn 0) x := (hab x).1
    have h3 : a ^ 2 * Q c x ≤ Q (cn 0) x := by
      calc a ^ 2 * Q c x = (a * nrm c x) ^ 2 := by rw [mul_pow, nrm_sq c x]
        _ ≤ nrm (cn 0) x ^ 2 := pow_le_pow_left₀ (mul_nonneg ha.le (Real.sqrt_nonneg _)) h2 2
        _ = Q (cn 0) x := nrm_sq _ _
    calc |Q (cn n) x - Q (cn 0) x| ≤ ε n * Q c x := h1
      _ ≤ |ε n| * Q c x := mul_le_mul_of_nonneg_right (le_abs_self _) (Q_nonneg _ _)
      _ ≤ δ n * Q (cn 0) x := by
        simp only [hδ]
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith [abs_nonneg (ε n), Q_nonneg c x]
  -- the main estimate
  have key : ∀ n, (1 - 2 * δ n) * Q (cn 0) (kn 0 w - kn n w) ≤ 3 * δ n * Q (cn 0) (kn 0 w) := by
    intro n
    set K := kn 0 w
    set kk := kn n w
    set d := K - kk with hd
    have e1 := Q_sub (cn 0) K kk
    have hK1 : (cn 0).inner K kk = (kk : X → ℂ) w := hkn 0 w kk
    have hk1 : (cn n).inner kk kk = (kk : X → ℂ) w := hkn n w kk
    have hK2 : (cn 0).inner K K = (K : X → ℂ) w := hkn 0 w K
    have hk2 : (cn n).inner kk K = (K : X → ℂ) w := hkn n w K
    have qn : Q (cn n) kk = RCLike.re ((kk : X → ℂ) w) := by unfold Q; rw [hk1]
    have q0 : Q (cn 0) K = RCLike.re ((K : X → ℂ) w) := by unfold Q; rw [hK2]
    rw [hK1, ← qn] at e1
    have e2 := Q_sub (cn n) K kk
    rw [re_symm (cn n) kk K, hk2, ← q0] at e2
    have e2' := Q_nonneg (cn n) (K - kk)
    have c1 := hcomp n K
    have c2 := hcomp n kk
    rw [abs_le] at c1 c2
    have e4 := Q_sub (cn 0) K d
    have e5 := Q_add (cn 0) K d
    have hkd : K - d = kk := by rw [hd]; abel
    rw [hkd] at e4
    have e6 := Q_nonneg (cn 0) (K + d)
    have hkk : Q (cn 0) kk ≤ 2 * Q (cn 0) K + 2 * Q (cn 0) d := by linarith
    have hδn := hδ0 n
    have m1 : δ n * Q (cn 0) kk ≤ δ n * (2 * Q (cn 0) K + 2 * Q (cn 0) d) :=
      mul_le_mul_of_nonneg_left hkk hδn
    have hdd : Q (cn 0) d ≤ δ n * Q (cn 0) K + δ n * Q (cn 0) kk := by
      rw [hd]; linarith
    nlinarith
  -- evaluation bound
  have heval : ∀ n, ‖((kn n w : H) : X → ℂ) z - ((kn 0 w : H) : X → ℂ) z‖ ^ 2 ≤
      Q (cn 0) (kn 0 z) * Q (cn 0) (kn 0 w - kn n w) := by
    intro n
    have h1 : ((kn n w : H) : X → ℂ) z - ((kn 0 w : H) : X → ℂ) z =
        -(((kn 0 w - kn n w : H) : X → ℂ) z) := by
      simp
    rw [h1, norm_neg, ← hkn 0 z (kn 0 w - kn n w)]
    exact cs (cn 0) _ _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set C := Q (cn 0) (kn 0 z) * (6 * Q (cn 0) (kn 0 w))
  have hC : 0 ≤ C := mul_nonneg (Q_nonneg _ _) (mul_nonneg (by norm_num) (Q_nonneg _ _))
  have hev : ∀ᶠ n in atTop, δ n ≤ 1 / 4 :=
    hδt.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hlim : Tendsto (fun n => Real.sqrt (C * δ n)) atTop (𝓝 0) := by
    have := ((hδt.const_mul C).sqrt)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [hev] with n hn
  apply Real.le_sqrt_of_sq_le
  have hk := key n
  have hq := Q_nonneg (cn 0) (kn 0 w - kn n w)
  have hd6 : Q (cn 0) (kn 0 w - kn n w) ≤ 6 * δ n * Q (cn 0) (kn 0 w) := by
    have hK0 := Q_nonneg (cn 0) (kn 0 w)
    nlinarith [hδ0 n]
  calc ‖((kn n w : H) : X → ℂ) z - ((kn 0 w : H) : X → ℂ) z‖ ^ 2
      ≤ Q (cn 0) (kn 0 z) * Q (cn 0) (kn 0 w - kn n w) := heval n
    _ ≤ Q (cn 0) (kn 0 z) * (6 * δ n * Q (cn 0) (kn 0 w)) :=
        mul_le_mul_of_nonneg_left hd6 (Q_nonneg _ _)
    _ = C * δ n := by simp only [C]; ring
