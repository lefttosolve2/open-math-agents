import OMAStatements.S_mo_388602
import Mathlib.Tactic.Group
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace OMA

open OMA.S_mo_388602

/-! ### Part 1: Cartan's general transvection and closed-form triangle holonomy -/

private theorem prove_part1 : Part1 := by
  intro G _ S
  have hact : ∀ X M : G, InSymSpace S X → InSymSpace S M →
      ∀ x : G, cartanTransv X M x = symAction S (M * X⁻¹) x := by
    intro X M hX hM x
    unfold cartanTransv geoInv symAction
    rw [map_mul, map_inv, hM, hX]
    group
  have hcomp : ∀ g₁ g₂ x : G,
      symAction S g₂ (symAction S g₁ x) = symAction S (g₂ * g₁) x := by
    intro g₁ g₂ x
    unfold symAction
    rw [map_mul, mul_inv_rev]
    group
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Geodesic inversion properties
    intro p x hp hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold InSymSpace geoInv at *
      rw [map_mul, map_mul, map_inv, hp, hx]
      group
    · unfold geoInv; group
    · unfold geoInv; group
    · intro q _; unfold geoInv; group
  · -- Midpoint transvection equals left G-action by M * A⁻¹
    intro A B M hA hM hmid
    refine ⟨?_, hact A M hA hM⟩
    unfold cartanTransv
    have hAA : geoInv A A = A := by unfold geoInv; group
    rw [hAA, hmid]
  · -- General triangle holonomy
    intro A B C M₁ M₂ M₃ hA hB hC hM₁ hM₂ hM₃ h1 h2 h3
    dsimp only
    have hhol : ∀ x : G,
        cartanTransv C M₃ (cartanTransv B M₂ (cartanTransv A M₁ x)) =
          symAction S ((M₃ * C⁻¹) * (M₂ * B⁻¹) * (M₁ * A⁻¹)) x := by
      intro x
      rw [hact A M₁ hA hM₁ x, hact B M₂ hB hM₂, hact C M₃ hC hM₃, hcomp, hcomp, ← mul_assoc]
    have hfix : symAction S ((M₃ * C⁻¹) * (M₂ * B⁻¹) * (M₁ * A⁻¹)) A = A := by
      rw [← hhol A]
      have ha : cartanTransv A M₁ A = B := by
        unfold cartanTransv
        have : geoInv A A = A := by unfold geoInv; group
        rw [this, h1]
      have hb : cartanTransv B M₂ B = C := by
        unfold cartanTransv
        have : geoInv B B = B := by unfold geoInv; group
        rw [this, h2]
      have hc : cartanTransv C M₃ C = A := by
        unfold cartanTransv
        have : geoInv C C = C := by unfold geoInv; group
        rw [this, h3]
      rw [ha, hb, hc]
    refine ⟨hhol, hfix, ?_⟩
    intro hA1
    subst hA1
    let k : G := (M₃ * C⁻¹) * (M₂ * B⁻¹) * (M₁ * (1 : G)⁻¹)
    have hfix1 : k * (S.sigma k)⁻¹ = 1 := by
      have hf : symAction S k 1 = 1 := hfix
      unfold symAction at hf
      simpa [mul_one] using hf
    have hsig : S.sigma k = k := by
      have hmul := congrArg (· * S.sigma k) hfix1
      simpa [mul_assoc] using hmul.symm
    refine ⟨hsig, fun x => ?_⟩
    unfold symAction
    rw [hsig]
  · -- Closed-form square-root formula
    intro u v w hu hv hw hrel
    dsimp only
    have hp : InSymSpace S (u * u) := by
      unfold InSymSpace at *; rw [map_mul, hu]; group
    have hq : InSymSpace S (v * v) := by
      unfold InSymSpace at *; rw [map_mul, hv]; group
    have hM2 : InSymSpace S (u * w * u) := by
      unfold InSymSpace at *; rw [map_mul, map_mul, hu, hw]; group
    have h1S : InSymSpace S (1 : G) := by unfold InSymSpace; simp
    have hmid1 : geoInv u 1 = u * u := by unfold geoInv; group
    have hmid2 : geoInv (u * w * u) (u * u) = v * v := by
      unfold geoInv
      calc
        u * w * u * (u * u)⁻¹ * (u * w * u) = u * (w * w) * u := by group
        _ = v * v := hrel
    have hmid3 : geoInv v (v * v) = 1 := by unfold geoInv; group
    have hk_sig : S.sigma (v⁻¹ * u * w) = v⁻¹ * u * w := by
      rw [map_mul, map_mul, map_inv, hu, hv, hw, inv_inv]
      apply mul_left_cancel (a := v)
      apply mul_right_cancel (b := w)
      calc
        v * (v * u⁻¹ * w⁻¹) * w = (v * v) * u⁻¹ := by group
        _ = (u * (w * w) * u) * u⁻¹ := by rw [hrel]
        _ = v * (v⁻¹ * u * w) * w := by group
    have hk_eq : (v * (v * v)⁻¹) * (u * w * u * (u * u)⁻¹) * (u * (1 : G)⁻¹) = v⁻¹ * u * w := by
      group
    have hhol : ∀ x : G,
        cartanTransv (v * v) v (cartanTransv (u * u) (u * w * u) (cartanTransv 1 u x)) =
          (v⁻¹ * u * w) * x * (v⁻¹ * u * w)⁻¹ := by
      intro x
      rw [hact 1 u h1S hu x, hact (u * u) (u * w * u) hp hM2, hact (v * v) v hq hv]
      rw [hcomp, hcomp, hk_eq]
      unfold symAction
      rw [hk_sig]
    have hcomm_triv : u * v = v * u → w = u⁻¹ * v → v⁻¹ * u * w = 1 := by
      intro _ hwv; rw [hwv]; group
    have hmid2_rev : geoInv (u * w * u) (v * v) = u * u := by
      have hinv : ∀ a b : G, geoInv a (geoInv a b) = b := by intro a b; unfold geoInv; group
      rw [← hmid2, hinv]
    have hrev_k : u * (u * u)⁻¹ * (u * w * u * (v * v)⁻¹) * v = (v⁻¹ * u * w)⁻¹ := by
      apply mul_left_cancel (a := w)
      apply mul_right_cancel (b := v⁻¹)
      calc
        w * (u * (u * u)⁻¹ * (u * w * u * (v * v)⁻¹) * v) * v⁻¹
            = (w * w) * u * (v * v)⁻¹ := by group
        _ = u⁻¹ * (u * (w * w) * u) * (v * v)⁻¹ := by group
        _ = u⁻¹ * (v * v) * (v * v)⁻¹ := by rw [hrel]
        _ = w * (v⁻¹ * u * w)⁻¹ * v⁻¹ := by group
    have hhol_rev : ∀ x : G,
        cartanTransv (u * u) u (cartanTransv (v * v) (u * w * u) (cartanTransv 1 v x)) =
          (v⁻¹ * u * w)⁻¹ * x * (v⁻¹ * u * w) := by
      intro x
      rw [hact 1 v h1S hv x, hact (v * v) (u * w * u) hq hM2, hact (u * u) u hp hu]
      rw [hcomp, hcomp]
      have hprod :
          u * (u * u)⁻¹ * (u * w * u * (v * v)⁻¹) * (v * (1 : G)⁻¹) = (v⁻¹ * u * w)⁻¹ := by
        simpa [mul_assoc, inv_one, mul_one] using hrev_k
      rw [hprod]
      unfold symAction
      rw [map_inv, hk_sig, inv_inv]
    exact ⟨hp, hq, hM2, hmid1, hmid2, hmid3, hk_sig, hhol, hcomm_triv,
      hmid2_rev, hrev_k, hhol_rev⟩

/-! ### Part 2: Spherical symmetric space `S^{m-1} = SO(m)/SO(m-1)` -/

private lemma vecDot_comm : ∀ (m : Nat) (u v : Fin m → Rat), vecDot m u v = vecDot m v u
  | 0, _, _ => rfl
  | m + 1, u, v => by
      simp only [vecDot]
      rw [vecDot_comm m]
      ring

private lemma vecDot_add_left :
    ∀ (m : Nat) (u v w : Fin m → Rat),
      vecDot m (fun i => u i + v i) w = vecDot m u w + vecDot m v w
  | 0, _, _, _ => by simp [vecDot]
  | m + 1, u, v, w => by
      simp only [vecDot]
      rw [vecDot_add_left m]
      ring

private lemma vecDot_add_right :
    ∀ (m : Nat) (u v w : Fin m → Rat),
      vecDot m u (fun i => v i + w i) = vecDot m u v + vecDot m u w
  | 0, _, _, _ => by simp [vecDot]
  | m + 1, u, v, w => by
      simp only [vecDot]
      rw [vecDot_add_right m]
      ring

private lemma vecDot_sub_left :
    ∀ (m : Nat) (u v w : Fin m → Rat),
      vecDot m (fun i => u i - v i) w = vecDot m u w - vecDot m v w
  | 0, _, _, _ => by simp [vecDot]
  | m + 1, u, v, w => by
      simp only [vecDot]
      rw [vecDot_sub_left m]
      ring

private lemma vecDot_sub_right :
    ∀ (m : Nat) (u v w : Fin m → Rat),
      vecDot m u (fun i => v i - w i) = vecDot m u v - vecDot m u w
  | 0, _, _, _ => by simp [vecDot]
  | m + 1, u, v, w => by
      simp only [vecDot]
      rw [vecDot_sub_right m]
      ring

private lemma vecDot_smul_left :
    ∀ (m : Nat) (c : Rat) (u v : Fin m → Rat),
      vecDot m (fun i => c * u i) v = c * vecDot m u v
  | 0, _, _, _ => by simp [vecDot]
  | m + 1, c, u, v => by
      simp only [vecDot]
      rw [vecDot_smul_left m]
      ring

private lemma vecDot_smul_right :
    ∀ (m : Nat) (c : Rat) (u v : Fin m → Rat),
      vecDot m u (fun i => c * v i) = c * vecDot m u v
  | 0, _, _, _ => by simp [vecDot]
  | m + 1, c, u, v => by
      simp only [vecDot]
      rw [vecDot_smul_right m]
      ring

private lemma vecDot_self_nonneg : ∀ (m : Nat) (u : Fin m → Rat), 0 ≤ vecDot m u u
  | 0, _ => le_refl 0
  | m + 1, u => by
      simp only [vecDot]
      have h1 := vecDot_self_nonneg m (fun i => u i.castSucc)
      have h2 : 0 ≤ u (Fin.last m) * u (Fin.last m) := mul_self_nonneg _
      linarith

private lemma vecDot_self_eq_zero :
    ∀ (m : Nat) (u : Fin m → Rat), vecDot m u u = 0 → ∀ i, u i = 0
  | 0, _, _, i => Fin.elim0 i
  | m + 1, u, h, i => by
      simp only [vecDot] at h
      have h1 := vecDot_self_nonneg m (fun j => u j.castSucc)
      have h2 : 0 ≤ u (Fin.last m) * u (Fin.last m) := mul_self_nonneg _
      have hm : vecDot m (fun j => u j.castSucc) (fun j => u j.castSucc) = 0 := by linarith
      have hl : u (Fin.last m) * u (Fin.last m) = 0 := by linarith
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact mul_self_eq_zero.mp hl
      · exact vecDot_self_eq_zero m (fun j => u j.castSucc) hm j

private lemma sphereMidInv_sphereInv (m : Nat) (A B : Fin m → Rat)
    (hA : vecDot m A A = 1) (hAB : 1 + vecDot m A B ≠ 0) (Z : Fin m → Rat) :
    sphereMidInv m A B (sphereInv m A Z) = sphereTransv m A B Z := by
  funext i
  unfold sphereMidInv sphereInv sphereTransv
  have hd :
      vecDot m (fun j => A j + B j) (fun j => 2 * vecDot m A Z * A j - Z j) =
        2 * vecDot m A Z * (1 + vecDot m A B) - (vecDot m A Z + vecDot m B Z) := by
    rw [vecDot_sub_right, vecDot_smul_right, vecDot_add_left, vecDot_add_left,
      hA, vecDot_comm m B A]
  have hd2 : vecDot m (fun j => A j + B j) Z = vecDot m A Z + vecDot m B Z :=
    vecDot_add_left m A B Z
  rw [hd, hd2]
  field_simp [hAB]
  ring

private lemma sphereTransv_dot (m : Nat) (A B : Fin m → Rat)
    (hA : vecDot m A A = 1) (hB : vecDot m B B = 1) (hAB : 1 + vecDot m A B ≠ 0)
    (X Y : Fin m → Rat) :
    vecDot m (sphereTransv m A B X) (sphereTransv m A B Y) = vecDot m X Y := by
  have h1 : ∀ U V : Fin m → Rat,
      vecDot m (sphereInv m A U) (sphereInv m A V) = vecDot m U V := by
    intro U V
    unfold sphereInv
    rw [vecDot_sub_left, vecDot_sub_right, vecDot_sub_right,
      vecDot_smul_left, vecDot_smul_left, vecDot_smul_right, vecDot_smul_right,
      hA, vecDot_comm m A V, vecDot_comm m U A]
    ring
  have h2 : ∀ U V : Fin m → Rat,
      vecDot m (sphereMidInv m A B U) (sphereMidInv m A B V) = vecDot m U V := by
    intro U V
    unfold sphereMidInv
    have hsum : vecDot m (fun j => A j + B j) (fun j => A j + B j) = 2 * (1 + vecDot m A B) := by
      rw [vecDot_add_left, vecDot_add_right, vecDot_add_right, hA, hB, vecDot_comm m B A]
      ring
    rw [vecDot_sub_left, vecDot_sub_right, vecDot_sub_right,
      vecDot_smul_left, vecDot_smul_left, vecDot_smul_right, vecDot_smul_right,
      hsum, vecDot_comm m U (fun j => A j + B j)]
    field_simp [hAB]
    ring
  rw [← sphereMidInv_sphereInv m A B hA hAB X, ← sphereMidInv_sphereInv m A B hA hAB Y]
  rw [h2, h1]

private lemma sphereTransv_apply_A (m : Nat) (A B : Fin m → Rat)
    (hA : vecDot m A A = 1) (hAB : 1 + vecDot m A B ≠ 0) :
    sphereTransv m A B A = B := by
  funext i
  unfold sphereTransv
  rw [hA, vecDot_add_left, hA, vecDot_comm m B A]
  field_simp [hAB]
  ring

private lemma sphereTransv_apply_orth (m : Nat) (A B V : Fin m → Rat)
    (hAV : vecDot m A V = 0) (hBV : vecDot m B V = 0) :
    sphereTransv m A B V = V := by
  funext i
  unfold sphereTransv
  rw [vecDot_add_left, hAV, hBV]
  ring

private lemma sphereTransv_add (m : Nat) (A B X Y : Fin m → Rat) :
    sphereTransv m A B (fun i => X i + Y i) =
      fun i => sphereTransv m A B X i + sphereTransv m A B Y i := by
  funext i
  unfold sphereTransv
  rw [vecDot_add_right, vecDot_add_right]
  ring

private lemma sphereTransv_smul (m : Nat) (A B : Fin m → Rat) (c : Rat) (X : Fin m → Rat) :
    sphereTransv m A B (fun i => c * X i) = fun i => c * sphereTransv m A B X i := by
  funext i
  unfold sphereTransv
  rw [vecDot_smul_right, vecDot_smul_right]
  ring

private lemma sphereTransv_self (m : Nat) (A : Fin m → Rat) (hA : vecDot m A A = 1)
    (Z : Fin m → Rat) :
    sphereTransv m A A Z = Z := by
  funext i
  unfold sphereTransv
  rw [vecDot_add_left, hA]
  ring

private lemma sphereHol_coplanar (m : Nat) (A B C : Fin m → Rat)
    (hA : vecDot m A A = 1) (hB : vecDot m B B = 1) (hC : vecDot m C C = 1)
    (hAB : 1 + vecDot m A B ≠ 0) (hBC : 1 + vecDot m B C ≠ 0) (hCA : 1 + vecDot m C A ≠ 0)
    (α β : Rat) (hlin : ∀ i, C i = α * A i + β * B i) (Z : Fin m → Rat) :
    sphereHol m A B C Z = Z := by
  set d : Rat := vecDot m A B
  have hCfun : C = fun i => α * A i + β * B i := funext hlin
  have hAC : vecDot m A C = α + β * d := by
    rw [hCfun, vecDot_add_right, vecDot_smul_right, vecDot_smul_right, hA]
    ring
  have hCA_dot : vecDot m C A = α + β * d := by rw [vecDot_comm, hAC]
  have hBC_dot : vecDot m B C = α * d + β := by
    rw [hCfun, vecDot_add_right, vecDot_smul_right, vecDot_smul_right, hB, vecDot_comm m B A]
    ring
  have hnorm : α * α + 2 * α * β * d + β * β = 1 := by
    have h := hC
    rw [hCfun, vecDot_add_left, vecDot_add_right, vecDot_add_right,
      vecDot_smul_left, vecDot_smul_left, vecDot_smul_left, vecDot_smul_left,
      vecDot_smul_right, vecDot_smul_right, vecDot_smul_right, vecDot_smul_right,
      hA, hB, vecDot_comm m B A] at h
    linarith
  by_cases hd1 : 1 - d = 0
  · have hd_eq : d = 1 := by linarith
    have hBA_eq : B = A := by
      have hdiff : vecDot m (fun i => B i - A i) (fun i => B i - A i) = 0 := by
        rw [vecDot_sub_left, vecDot_sub_right, vecDot_sub_right, hA, hB, vecDot_comm m B A]
        change 1 - d - (d - 1) = 0
        linarith
      funext i
      have hi := vecDot_self_eq_zero m (fun i => B i - A i) hdiff i
      linarith
    have hαβ2 : (α + β) * (α + β) = 1 := by
      rw [hd_eq] at hnorm; linarith
    have hαβ_ne : 1 + (α + β) ≠ 0 := by
      rw [hCA_dot, hd_eq] at hCA
      intro h0; apply hCA; linarith
    have hαβ : α + β = 1 := by
      have hfac : (α + β - 1) * (α + β + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · exact absurd (by linarith) hαβ_ne
    have hCA_eq : C = A := by
      funext i
      rw [hlin i, hBA_eq]
      calc α * A i + β * A i = (α + β) * A i := by ring
        _ = 1 * A i := by rw [hαβ]
        _ = A i := by ring
    unfold sphereHol
    rw [hBA_eq, hCA_eq, sphereTransv_self m A hA, sphereTransv_self m A hA, sphereTransv_self m A hA]
  · have h1md2 : 1 - d * d ≠ 0 := by
      have hfac : 1 - d * d = (1 - d) * (1 + d) := by ring
      rw [hfac]
      exact mul_ne_zero hd1 hAB
    let W : Fin m → Rat := fun i => B i - d * A i
    let cA : Rat := vecDot m A Z
    let cW : Rat := vecDot m W Z / (1 - d * d)
    let V : Fin m → Rat := fun i => Z i - (cA * A i + cW * W i)
    have hWW : vecDot m W W = 1 - d * d := by
      dsimp [W]
      rw [vecDot_sub_left, vecDot_sub_right, vecDot_sub_right,
        vecDot_smul_left, vecDot_smul_left, vecDot_smul_right, vecDot_smul_right,
        hA, hB, vecDot_comm m B A]
      change 1 - d * d - (d * d - d * (d * 1)) = 1 - d * d
      ring
    have hAW : vecDot m A W = 0 := by
      dsimp [W]
      rw [vecDot_sub_right, vecDot_smul_right, hA]
      change d - d * 1 = 0
      ring
    have hAV : vecDot m A V = 0 := by
      dsimp [V]
      rw [vecDot_sub_right, vecDot_add_right, vecDot_smul_right, vecDot_smul_right, hA, hAW]
      dsimp [cA]
      ring
    have hWV : vecDot m W V = 0 := by
      dsimp [V]
      rw [vecDot_sub_right, vecDot_add_right, vecDot_smul_right, vecDot_smul_right,
        vecDot_comm m W A, hAW, hWW]
      dsimp [cW]
      have hcancel : vecDot m W Z / (1 - d * d) * (1 - d * d) = vecDot m W Z :=
        div_mul_cancel₀ _ h1md2
      rw [hcancel]
      ring
    have hBV : vecDot m B V = 0 := by
      have hB_eq : B = fun i => W i + d * A i := by funext i; dsimp [W]; ring
      rw [hB_eq, vecDot_add_left, vecDot_smul_left, hWV, hAV]
      ring
    have hCV : vecDot m C V = 0 := by
      rw [hCfun, vecDot_add_left, vecDot_smul_left, vecDot_smul_left, hAV, hBV]
      ring
    have hZ_eq : Z = fun i => (cA * A i + cW * W i) + V i := by
      funext i; dsimp [V]; ring
    have hH_add : ∀ X Y : Fin m → Rat,
        sphereHol m A B C (fun i => X i + Y i) =
          fun i => sphereHol m A B C X i + sphereHol m A B C Y i := by
      intro X Y
      unfold sphereHol
      rw [sphereTransv_add, sphereTransv_add, sphereTransv_add]
    have hH_smul : ∀ (c : Rat) (X : Fin m → Rat),
        sphereHol m A B C (fun i => c * X i) = fun i => c * sphereHol m A B C X i := by
      intro c X
      unfold sphereHol
      rw [sphereTransv_smul, sphereTransv_smul, sphereTransv_smul]
    have hHA : sphereHol m A B C A = A := by
      unfold sphereHol
      rw [sphereTransv_apply_A m A B hA hAB,
        sphereTransv_apply_A m B C hB hBC,
        sphereTransv_apply_A m C A hC hCA]
    have hHV : sphereHol m A B C V = V := by
      unfold sphereHol
      rw [sphereTransv_apply_orth m A B V hAV hBV,
        sphereTransv_apply_orth m B C V hBV hCV,
        sphereTransv_apply_orth m C A V hCV hAV]
    have hHW : sphereHol m A B C W = W := by
      unfold sphereHol
      have hs1 : sphereTransv m A B W = fun i => d * B i - A i := by
        funext i
        unfold sphereTransv
        have hBW : vecDot m B W = 1 - d * d := by
          dsimp [W]
          rw [vecDot_sub_right, vecDot_smul_right, hB, vecDot_comm m B A]
        rw [vecDot_add_left, hAW, hBW]
        dsimp [W]
        have h1pd : 1 + d ≠ 0 := hAB
        have hdiv : (0 + (1 - d * d)) / (1 + d) = 1 - d := by
          rw [div_eq_iff h1pd]; ring
        change B i - d * A i + 2 * 0 * B i - (0 + (1 - d * d)) / (1 + d) * (A i + B i) = d * B i - A i
        rw [hdiv]
        ring
      have hs2 : sphereTransv m B C (fun i => d * B i - A i) =
          fun i => (α + β * d) * B i - (α * d + β) * A i := by
        funext i
        unfold sphereTransv
        have hB1 : vecDot m B (fun j => d * B j - A j) = 0 := by
          rw [vecDot_sub_right, vecDot_smul_right, hB, vecDot_comm m B A]
          ring
        have hC1 : vecDot m C (fun j => d * B j - A j) = -α * (1 - d * d) := by
          rw [vecDot_sub_right, vecDot_smul_right, vecDot_comm m C B, hBC_dot, hCA_dot]
          ring
        rw [vecDot_add_left, hB1, hC1, hBC_dot, hlin i]
        have hden : 1 + (α * d + β) ≠ 0 := by rwa [← hBC_dot]
        apply mul_right_cancel₀ hden
        have hdiv : (0 + -α * (1 - d * d)) / (1 + (α * d + β)) *
            (B i + (α * A i + β * B i)) * (1 + (α * d + β)) =
            -α * (1 - d * d) * (B i + (α * A i + β * B i)) := by
          rw [mul_right_comm, div_mul_cancel₀ _ hden]; ring
        rw [sub_mul, hdiv]
        have hpoly :
            (d * B i - A i + 2 * 0 * (α * A i + β * B i)) * (1 + (α * d + β)) -
                -α * (1 - d * d) * (B i + (α * A i + β * B i)) -
              ((α + β * d) * B i - (α * d + β) * A i) * (1 + (α * d + β)) =
              (α * α + 2 * α * β * d + β * β - 1) * (A i - d * B i) := by ring
        have hzero : (α * α + 2 * α * β * d + β * β - 1) * (A i - d * B i) = 0 := by
          rw [hnorm]; ring
        linarith
      have hs3 : sphereTransv m C A (fun i => (α + β * d) * B i - (α * d + β) * A i) = W := by
        funext i
        unfold sphereTransv
        have hC2 : vecDot m C (fun j => (α + β * d) * B j - (α * d + β) * A j) = 0 := by
          rw [vecDot_sub_right, vecDot_smul_right, vecDot_smul_right,
            vecDot_comm m C B, hBC_dot, hCA_dot]
          ring
        have hA2 : vecDot m A (fun j => (α + β * d) * B j - (α * d + β) * A j) =
            -β * (1 - d * d) := by
          rw [vecDot_sub_right, vecDot_smul_right, vecDot_smul_right, hA]
          change (α + β * d) * d - (α * d + β) * 1 = -β * (1 - d * d)
          ring
        rw [vecDot_add_left, hC2, hA2, hCA_dot, hlin i]
        dsimp [W]
        have hden : 1 + (α + β * d) ≠ 0 := by rwa [← hCA_dot]
        apply mul_right_cancel₀ hden
        have hdiv : (0 + -β * (1 - d * d)) / (1 + (α + β * d)) *
            (α * A i + β * B i + A i) * (1 + (α + β * d)) =
            -β * (1 - d * d) * (α * A i + β * B i + A i) := by
          rw [mul_right_comm, div_mul_cancel₀ _ hden]; ring
        rw [sub_mul, hdiv]
        have hpoly :
            ((α + β * d) * B i - (α * d + β) * A i + 2 * 0 * A i) * (1 + (α + β * d)) -
                -β * (1 - d * d) * (α * A i + β * B i + A i) -
              (B i - d * A i) * (1 + (α + β * d)) =
              (α * α + 2 * α * β * d + β * β - 1) * (B i - d * A i) := by ring
        have hzero : (α * α + 2 * α * β * d + β * β - 1) * (B i - d * A i) = 0 := by
          rw [hnorm]; ring
        linarith
      rw [hs1, hs2, hs3]
    rw [hZ_eq, hH_add, hH_add, hH_smul, hH_smul, hHA, hHW, hHV]

private lemma vecDot3_expand (u v : Fin 3 → Rat) :
    vecDot 3 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [vecDot]
  change 0 + u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
  ring

private theorem prove_part2 : Part2 := by
  refine ⟨?_, ?_, ?_⟩
  · -- General S^{m-1} transvection properties
    intro m A B hA hB hAB
    exact ⟨sphereMidInv_sphereInv m A B hA hAB,
      sphereTransv_dot m A B hA hB hAB,
      sphereTransv_apply_A m A B hA hAB,
      sphereTransv_apply_orth m A B⟩
  · -- General triangle holonomy properties on S^{m-1}
    intro m A B C hA hB hC hAB hBC hCA
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold sphereHol
      rw [sphereTransv_apply_A m A B hA hAB,
        sphereTransv_apply_A m B C hB hBC,
        sphereTransv_apply_A m C A hC hCA]
    · intro X Y
      unfold sphereHol
      rw [sphereTransv_dot m C A hC hA hCA,
        sphereTransv_dot m B C hB hC hBC,
        sphereTransv_dot m A B hA hB hAB]
    · intro V hAV hBV hCV
      unfold sphereHol
      rw [sphereTransv_apply_orth m A B V hAV hBV,
        sphereTransv_apply_orth m B C V hBV hCV,
        sphereTransv_apply_orth m C A V hCV hAV]
    · intro α β hlin Z
      exact sphereHol_coplanar m A B C hA hB hC hAB hBC hCA α β hlin Z
  · -- Exact spherical-area rotation family (e₁, e₂, (0, c, s)) on S²
    intro c s hcs hc1
    have h12 : vecDot 3 e1Vec e2Vec = 0 := by
      rw [vecDot3_expand]; simp [e1Vec, e2Vec]
    have h23 : vecDot 3 e2Vec (csVec c s) = c := by
      rw [vecDot3_expand]; simp [e2Vec, csVec]
    have h31 : vecDot 3 (csVec c s) e1Vec = 0 := by
      rw [vecDot3_expand]; simp [e1Vec, csVec]
    have he11 : vecDot 3 e1Vec e1Vec = 1 := by
      rw [vecDot3_expand]; simp [e1Vec]
    have he22 : vecDot 3 e2Vec e2Vec = 1 := by
      rw [vecDot3_expand]; simp [e2Vec]
    have hcc : vecDot 3 (csVec c s) (csVec c s) = 1 := by
      rw [vecDot3_expand]; simp [csVec]; linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold sphereHol
      rw [sphereTransv_apply_A 3 e1Vec e2Vec he11 (by rw [h12]; norm_num),
        sphereTransv_apply_A 3 e2Vec (csVec c s) he22 (by rw [h23]; exact hc1),
        sphereTransv_apply_A 3 (csVec c s) e1Vec hcc (by rw [h31]; norm_num)]
    · -- H(e₂) = c * e₂ + s * e₃
      unfold sphereHol
      have hs1 : sphereTransv 3 e1Vec e2Vec e2Vec = fun i => -e1Vec i := by
        funext i
        unfold sphereTransv
        rw [vecDot_add_left, h12, he22]
        match i with
        | ⟨0, _⟩ => simp [e1Vec, e2Vec]
        | ⟨1, _⟩ => simp [e1Vec, e2Vec]
        | ⟨2, _⟩ => simp [e1Vec, e2Vec]
      have hs2 : sphereTransv 3 e2Vec (csVec c s) (fun i => -e1Vec i) = fun i => -e1Vec i := by
        apply sphereTransv_apply_orth
        · rw [vecDot3_expand]; simp [e1Vec, e2Vec]
        · rw [vecDot3_expand]; simp [e1Vec, csVec]
      rw [hs1, hs2]
      funext i
      unfold sphereTransv
      rw [vecDot_add_left, h31]
      have hce1 : vecDot 3 (csVec c s) (fun j => -e1Vec j) = 0 := by
        rw [vecDot3_expand]; simp [e1Vec, csVec]
      have he1m : vecDot 3 e1Vec (fun j => -e1Vec j) = -1 := by
        rw [vecDot3_expand]; simp [e1Vec]
      rw [hce1, he1m]
      match i with
      | ⟨0, _⟩ => simp [e1Vec, e2Vec, e3Vec, csVec]
      | ⟨1, _⟩ => simp [e1Vec, e2Vec, e3Vec, csVec]
      | ⟨2, _⟩ => simp [e1Vec, e2Vec, e3Vec, csVec]
    · -- H(e₃) = -s * e₂ + c * e₃
      unfold sphereHol
      have hs1 : sphereTransv 3 e1Vec e2Vec e3Vec = e3Vec := by
        apply sphereTransv_apply_orth
        · rw [vecDot3_expand]; simp [e1Vec, e3Vec]
        · rw [vecDot3_expand]; simp [e2Vec, e3Vec]
      have hs2 : sphereTransv 3 e2Vec (csVec c s) e3Vec =
          fun i => -s * e2Vec i + c * e3Vec i := by
        funext i
        unfold sphereTransv
        rw [vecDot_add_left, h23]
        have h2e3 : vecDot 3 e2Vec e3Vec = 0 := by
          rw [vecDot3_expand]; simp [e2Vec, e3Vec]
        have hce3 : vecDot 3 (csVec c s) e3Vec = s := by
          rw [vecDot3_expand]; simp [csVec, e3Vec]
        rw [h2e3, hce3]
        match i with
        | ⟨0, _⟩ => simp [e2Vec, e3Vec, csVec]
        | ⟨1, _⟩ =>
            simp only [e2Vec, e3Vec, csVec]
            change 0 + 2 * 0 * c - (0 + s) / (1 + c) * (1 + c) = -s * 1 + c * 0
            rw [zero_add, div_mul_cancel₀ _ hc1]
            ring
        | ⟨2, _⟩ =>
            simp only [e2Vec, e3Vec, csVec]
            change 1 + 2 * 0 * s - (0 + s) / (1 + c) * (0 + s) = -s * 0 + c * 1
            apply mul_right_cancel₀ hc1
            rw [zero_add, sub_mul, mul_right_comm (s / (1 + c)) s (1 + c), div_mul_cancel₀ _ hc1]
            linarith
      rw [hs1, hs2]
      apply sphereTransv_apply_orth
      · rw [vecDot3_expand]; simp [csVec, e2Vec, e3Vec]; ring
      · rw [vecDot3_expand]; simp [e1Vec, e2Vec, e3Vec]

/-! ### Part 3: Concrete non-compact affine symmetric space `GL₂(ℚ)/O₂(ℚ)` -/

private def m2Inv (X : Mat2) : Mat2 :=
  let Δ := m2Det X
  ⟨X.d / Δ, -X.b / Δ, -X.c / Δ, X.a / Δ⟩

private lemma m2Mul_assoc (X Y Z : Mat2) :
    m2Mul (m2Mul X Y) Z = m2Mul X (m2Mul Y Z) := by
  rcases X with ⟨_, _, _, _⟩
  rcases Y with ⟨_, _, _, _⟩
  rcases Z with ⟨_, _, _, _⟩
  simp only [m2Mul, Mat2.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma m2Mul_one_left (X : Mat2) : m2Mul m2One X = X := by
  rcases X with ⟨_, _, _, _⟩
  simp only [m2Mul, m2One, Mat2.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma m2Mul_one_right (X : Mat2) : m2Mul X m2One = X := by
  rcases X with ⟨_, _, _, _⟩
  simp only [m2Mul, m2One, Mat2.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma m2Det_mul (X Y : Mat2) : m2Det (m2Mul X Y) = m2Det X * m2Det Y := by
  simp only [m2Det, m2Mul]; ring

private lemma m2Det_one : m2Det m2One = 1 := by
  simp only [m2Det, m2One]; ring

private lemma m2Det_T (X : Mat2) : m2Det (m2T X) = m2Det X := by
  simp only [m2Det, m2T]; ring

private lemma m2T_T (X : Mat2) : m2T (m2T X) = X := by
  rcases X with ⟨_, _, _, _⟩; rfl

private lemma m2T_mul (X Y : Mat2) : m2T (m2Mul X Y) = m2Mul (m2T Y) (m2T X) := by
  rcases X with ⟨_, _, _, _⟩
  rcases Y with ⟨_, _, _, _⟩
  simp only [m2T, m2Mul, Mat2.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma m2Mul_inv_left (X : Mat2) (h : m2Det X ≠ 0) :
    m2Mul (m2Inv X) X = m2One := by
  rcases X with ⟨a, b, c, d⟩
  simp only [m2Det] at h
  simp only [m2Mul, m2Inv, m2Det, m2One, Mat2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ h
    rw [add_mul, mul_right_comm, div_mul_cancel₀ _ h, mul_right_comm, div_mul_cancel₀ _ h]; ring
  · apply mul_right_cancel₀ h
    rw [add_mul, mul_right_comm, div_mul_cancel₀ _ h, mul_right_comm, div_mul_cancel₀ _ h]; ring
  · apply mul_right_cancel₀ h
    rw [add_mul, mul_right_comm, div_mul_cancel₀ _ h, mul_right_comm, div_mul_cancel₀ _ h]; ring
  · apply mul_right_cancel₀ h
    rw [add_mul, mul_right_comm, div_mul_cancel₀ _ h, mul_right_comm, div_mul_cancel₀ _ h]; ring

private lemma m2Mul_inv_right (X : Mat2) (h : m2Det X ≠ 0) :
    m2Mul X (m2Inv X) = m2One := by
  rcases X with ⟨a, b, c, d⟩
  simp only [m2Det] at h
  simp only [m2Mul, m2Inv, m2Det, m2One, Mat2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ h
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ h, mul_assoc, div_mul_cancel₀ _ h]; ring
  · apply mul_right_cancel₀ h
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ h, mul_assoc, div_mul_cancel₀ _ h]; ring
  · apply mul_right_cancel₀ h
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ h, mul_assoc, div_mul_cancel₀ _ h]; ring
  · apply mul_right_cancel₀ h
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ h, mul_assoc, div_mul_cancel₀ _ h]; ring

private lemma m2Det_inv (X : Mat2) (h : m2Det X ≠ 0) : m2Det (m2Inv X) ≠ 0 := by
  intro h0
  have h1 : m2Det (m2Mul (m2Inv X) X) = 1 := by rw [m2Mul_inv_left X h, m2Det_one]
  rw [m2Det_mul, h0, zero_mul] at h1
  norm_num at h1

private theorem prove_part3 : Part3 := by
  let gl2Group : Group GL2Rat :=
    { mul := fun X Y => ⟨m2Mul X.val Y.val, by rw [m2Det_mul]; exact mul_ne_zero X.property Y.property⟩
      one := ⟨m2One, by rw [m2Det_one]; norm_num⟩
      inv := fun X => ⟨m2Inv X.val, m2Det_inv X.val X.property⟩
      mul_assoc := fun X Y Z => Subtype.ext (m2Mul_assoc X.val Y.val Z.val)
      one_mul := fun X => Subtype.ext (m2Mul_one_left X.val)
      mul_one := fun X => Subtype.ext (m2Mul_one_right X.val)
      inv_mul_cancel := fun X => Subtype.ext (m2Mul_inv_left X.val X.property) }
  let _ : Group GL2Rat := gl2Group
  let sigmaHom : GL2Rat →* GL2Rat :=
    { toFun := fun X => ⟨m2Inv (m2T X.val), m2Det_inv (m2T X.val) (by rw [m2Det_T]; exact X.property)⟩
      map_one' := by
        apply Subtype.ext
        change m2Inv (m2T m2One) = m2One
        simp only [m2Inv, m2T, m2Det, m2One, Mat2.mk.injEq]
        norm_num
      map_mul' := fun X Y => by
        apply Subtype.ext
        change m2Inv (m2T (m2Mul X.val Y.val)) = m2Mul (m2Inv (m2T X.val)) (m2Inv (m2T Y.val))
        have hTX : m2Det (m2T X.val) ≠ 0 := by rw [m2Det_T]; exact X.property
        have hTY : m2Det (m2T Y.val) ≠ 0 := by rw [m2Det_T]; exact Y.property
        have hTXY : m2Det (m2T (m2Mul X.val Y.val)) ≠ 0 := by
          rw [m2Det_T, m2Det_mul]; exact mul_ne_zero X.property Y.property
        have hR : m2Mul (m2T (m2Mul X.val Y.val))
            (m2Mul (m2Inv (m2T X.val)) (m2Inv (m2T Y.val))) = m2One := by
          rw [m2T_mul, m2Mul_assoc, ← m2Mul_assoc (m2T X.val), m2Mul_inv_right _ hTX,
            m2Mul_one_left, m2Mul_inv_right _ hTY]
        calc
          m2Inv (m2T (m2Mul X.val Y.val))
              = m2Mul (m2Inv (m2T (m2Mul X.val Y.val))) m2One := (m2Mul_one_right _).symm
          _ = m2Mul (m2Inv (m2T (m2Mul X.val Y.val)))
                (m2Mul (m2T (m2Mul X.val Y.val))
                  (m2Mul (m2Inv (m2T X.val)) (m2Inv (m2T Y.val)))) := by rw [hR]
          _ = m2Mul (m2Mul (m2Inv (m2T (m2Mul X.val Y.val))) (m2T (m2Mul X.val Y.val)))
                (m2Mul (m2Inv (m2T X.val)) (m2Inv (m2T Y.val))) := (m2Mul_assoc _ _ _).symm
          _ = m2Mul m2One (m2Mul (m2Inv (m2T X.val)) (m2Inv (m2T Y.val))) := by
                rw [m2Mul_inv_left _ hTXY]
          _ = m2Mul (m2Inv (m2T X.val)) (m2Inv (m2T Y.val)) := m2Mul_one_left _ }
  let S : SymmetricInvolution GL2Rat :=
    { sigma := sigmaHom
      invol := fun X => by
        apply Subtype.ext
        change m2Inv (m2T (m2Inv (m2T X.val))) = X.val
        have hTX : m2Det (m2T X.val) ≠ 0 := by rw [m2Det_T]; exact X.property
        have hITX : m2Det (m2T (m2Inv (m2T X.val))) ≠ 0 := by
          rw [m2Det_T]; exact m2Det_inv _ hTX
        have hprod : m2Mul (m2T (m2Inv (m2T X.val))) X.val = m2One := by
          calc
            m2Mul (m2T (m2Inv (m2T X.val))) X.val
                = m2Mul (m2T (m2Inv (m2T X.val))) (m2T (m2T X.val)) := by rw [m2T_T]
            _ = m2T (m2Mul (m2T X.val) (m2Inv (m2T X.val))) := (m2T_mul _ _).symm
            _ = m2T m2One := by rw [m2Mul_inv_right _ hTX]
            _ = m2One := rfl
        calc
          m2Inv (m2T (m2Inv (m2T X.val)))
              = m2Mul (m2Inv (m2T (m2Inv (m2T X.val)))) m2One := (m2Mul_one_right _).symm
          _ = m2Mul (m2Inv (m2T (m2Inv (m2T X.val))))
                (m2Mul (m2T (m2Inv (m2T X.val))) X.val) := by rw [hprod]
          _ = m2Mul (m2Mul (m2Inv (m2T (m2Inv (m2T X.val)))) (m2T (m2Inv (m2T X.val))))
                X.val := (m2Mul_assoc _ _ _).symm
          _ = m2Mul m2One X.val := by rw [m2Mul_inv_left _ hITX]
          _ = X.val := m2Mul_one_left _ }
  refine ⟨gl2Group, S, fun _ _ => rfl, rfl, fun X => ?_, ?_⟩
  · exact m2Mul_inv_right (m2T X.val) (by rw [m2Det_T]; exact X.property)
  · let uMat : Mat2 := ⟨2, 0, 0, 1⟩
    let vMat : Mat2 := ⟨2, -7 / 6, -7 / 6, 1⟩
    let wMat : Mat2 := ⟨239 / 300, -21 / 25, -21 / 25, 193 / 150⟩
    let u : GL2Rat := ⟨uMat, by simp [uMat, m2Det]⟩
    let v : GL2Rat := ⟨vMat, by simp [vMat, m2Det]; norm_num⟩
    let w : GL2Rat := ⟨wMat, by simp [wMat, m2Det]; norm_num⟩
    have hu_sym : InSymSpace S u := by
      apply Subtype.ext
      change m2Inv (m2T uMat) = m2Inv uMat
      rfl
    have hv_sym : InSymSpace S v := by
      apply Subtype.ext
      change m2Inv (m2T vMat) = m2Inv vMat
      rfl
    have hw_sym : InSymSpace S w := by
      apply Subtype.ext
      change m2Inv (m2T wMat) = m2Inv wMat
      rfl
    have hrel : u * (w * w) * u = v * v := by
      apply Subtype.ext
      change m2Mul (m2Mul uMat (m2Mul wMat wMat)) uMat = m2Mul vMat vMat
      simp only [uMat, vMat, wMat, m2Mul, Mat2.mk.injEq]
      norm_num
    have hk_val : (v⁻¹ * u * w).val = ⟨24 / 25, -7 / 25, 7 / 25, 24 / 25⟩ := by
      change m2Mul (m2Mul (m2Inv vMat) uMat) wMat = ⟨24 / 25, -7 / 25, 7 / 25, 24 / 25⟩
      simp only [uMat, vMat, wMat, m2Inv, m2Det, m2Mul, Mat2.mk.injEq]
      norm_num
    refine ⟨u, v, w, hu_sym, hv_sym, hw_sym,
      by simp [u, uMat, m2Tr]; norm_num, by simp [u, uMat, m2Det],
      by simp [v, vMat, m2Tr]; norm_num, by simp [v, vMat, m2Det]; norm_num,
      by simp [w, wMat, m2Tr]; norm_num, by simp [w, wMat, m2Det]; norm_num,
      hrel, ?_, ?_, ?_, ?_⟩
    · apply Subtype.ext
      change m2Inv (m2T (v⁻¹ * u * w).val) = (v⁻¹ * u * w).val
      rw [hk_val]
      simp only [m2Inv, m2T, m2Det, Mat2.mk.injEq]
      norm_num
    · intro h1
      have ha : (v⁻¹ * u * w).val.a = (1 : GL2Rat).val.a := congrArg (fun X : GL2Rat => X.val.a) h1
      rw [hk_val] at ha
      change (24 : Rat) / 25 = 1 at ha
      norm_num at ha
    · rw [hk_val]
      simp only [m2Mul, m2T, m2One, Mat2.mk.injEq]
      norm_num
    · rw [hk_val]
      simp only [m2Det]
      norm_num

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_388602.main :=
  ⟨OMA.prove_part1, OMA.prove_part2, OMA.prove_part3⟩
