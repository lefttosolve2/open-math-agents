-- Upstream: statements/mo-457905.lean (declaration OMA.S_mo_457905.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_457905
import Mathlib

open OMA.S_mo_457905

namespace SB457905

def lin {V : Type} [AddCommGroup V] [Module ℝ V] {J : V → V} (h : IsLinearEndo J) :
    V →ₗ[ℝ] V := ⟨⟨J, h.1⟩, h.2⟩

lemma lin_apply {V : Type} [AddCommGroup V] [Module ℝ V] {J : V → V} (h : IsLinearEndo J)
    (v : V) : lin h v = J v := rfl

def bil {V : Type} [AddCommGroup V] [Module ℝ V] {br : V → V → V} (h : IsLieBracket br) :
    V →ₗ[ℝ] V →ₗ[ℝ] V := LinearMap.mk₂ ℝ br h.1 h.2.1 h.2.2.1 h.2.2.2.1

lemma bil_apply {V : Type} [AddCommGroup V] [Module ℝ V] {br : V → V → V} (h : IsLieBracket br)
    (x y : V) : bil h x y = br x y := rfl

end SB457905

open SB457905

theorem OMA.solution : type_of% @OMA.S_mo_457905.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro V _ _ J hJ
    have hn : ∀ v, J (-v) = -J v := fun v => by rw [← lin_apply hJ.1, map_neg, lin_apply]
    refine ⟨⟨fun a b hab => ?_, fun y => ⟨-J y, by rw [hn, hJ.2, neg_neg]⟩⟩, fun x => ⟨by rw [hn, hJ.2, neg_neg], by rw [hJ.2, neg_neg]⟩, fun c v hv => ?_⟩
    · have := congrArg J hab
      rwa [hJ.2, hJ.2, neg_inj] at this
    · have h1 : J (J v) = (c * c) • v := by rw [hv, hJ.1.2, hv, smul_smul]
      rw [hJ.2] at h1
      have h2 : (c * c + 1) • v = 0 := by rw [add_smul, ← h1, one_smul, neg_add_cancel]
      have h3 : c * c + 1 ≠ 0 := by nlinarith [mul_self_nonneg c]
      exact (smul_eq_zero.1 h2).resolve_left h3
  · intro k J hJ
    set L := lin hJ.1
    have hL : L * L = (-1 : ℝ) • (1 : (Fin (2 * k + 1) → ℝ) →ₗ[ℝ] (Fin (2 * k + 1) → ℝ)) := by
      ext v i
      simp [L, Module.End.mul_apply, lin_apply, hJ.2]
    have hd := congrArg LinearMap.det hL
    rw [map_mul, LinearMap.det_smul, map_one, Module.finrank_fin_fun, mul_one,
      pow_succ, pow_mul] at hd
    norm_num at hd
    nlinarith [mul_self_nonneg (LinearMap.det L)]
  · intro V _ _ br J hb hJ
    have Jadd : ∀ a b, J (a + b) = J a + J b := hJ.1.1
    have Jsub : ∀ a b, J (a - b) = J a - J b := fun a b => by
      rw [← lin_apply hJ.1, map_sub]; rfl
    have Jneg : ∀ a, J (-a) = -J a := fun a => by rw [← lin_apply hJ.1, map_neg]; rfl
    have Jsmul : ∀ (c : ℝ) a, J (c • a) = c • J a := hJ.1.2
    have J0 : J 0 = 0 := by rw [← lin_apply hJ.1, map_zero]
    have JJ := hJ.2
    have bnl : ∀ a b, br (-a) b = -br a b := fun a b => by
      rw [← bil_apply hb, map_neg, LinearMap.neg_apply]; rfl
    have bnr : ∀ a b, br a (-b) = -br a b := fun a b => by
      rw [← bil_apply hb, map_neg]; rfl
    have bsl : ∀ a b c, br (a - b) c = br a c - br b c := fun a b c => by
      rw [← bil_apply hb, map_sub, LinearMap.sub_apply]; rfl
    have bsr : ∀ a b c, br a (b - c) = br a b - br a c := fun a b c => by
      rw [← bil_apply hb, map_sub]; rfl
    have bal : ∀ a, br a a = 0 := hb.2.2.2.2.1
    have banti : ∀ a b, br a b = -br b a := fun a b => by
      have := bal (a + b)
      rw [hb.1, hb.2.2.1, hb.2.2.1, bal, bal, zero_add, add_zero] at this
      exact eq_neg_of_add_eq_zero_left this
    have hN1 : ∀ x y, nijenhuis br J (J x) y = -J (nijenhuis br J x y) := by
      intro x y
      simp only [nijenhuis, JJ, bnl, bnr, Jsub, Jneg]
      abel
    refine ⟨fun x y => ?_, fun x => ?_, hN1, fun x y => ?_, fun x a b => ?_⟩
    · simp only [nijenhuis]
      rw [banti (J y) (J x), banti (J y) x, banti y (J x), banti y x]
      simp only [Jneg]
      abel
    · simp only [nijenhuis, bal, sub_zero]
      rw [banti x (J x), Jneg]
      abel
    · simp only [nijenhuis, JJ, bnl, bnr, Jsub, Jneg]
      abel
    · simp only [nijenhuis, Jadd, Jsmul, JJ, hb.2.2.1, hb.2.2.2.1, bnr, bal, smul_zero, smul_neg,
        zero_add, add_zero, Jneg, J0]
      rw [banti (J x) x]
      simp only [Jneg, Jadd, Jsmul, smul_neg]
      module
  · intro V _ _ br J hb hJ x y
    have Jadd : ∀ a b, J (a + b) = J a + J b := hJ.1.1
    have Jsub : ∀ a b, J (a - b) = J a - J b := fun a b => by
      rw [← lin_apply hJ.1, map_sub]; rfl
    simp only [complexBracketParts, nijenhuis, Jadd, Jsub]
    abel
  · intro V _ _ J hJ
    have J0 : J 0 = 0 := by rw [← lin_apply hJ.1, map_zero]
    refine ⟨fun u v => by simp [diffNijenhuis, J0], fun A Ainv hA hAi h1 h2 => ⟨⟨fun x y => ?_, fun c x => ?_⟩, fun x => ?_⟩⟩
    · simp only [hAi.1, hJ.1.1, hA.1]
    · simp only [hAi.2, hJ.1.2, hA.2]
    · simp only [h2, hJ.2]
      rw [show -(Ainv x) = Ainv (-x) from (map_neg (lin hAi) x).symm, h1]
  · intro r hr0 hr1 N
    simp only [schauderPartialSum]
    rw [geom_sum_eq hr1.ne]
    have h1 : 0 < 1 - r := by linarith
    have h2 : 0 ≤ r ^ N := pow_nonneg hr0 N
    have h3 : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
      rw [div_eq_div_iff (sub_ne_zero.2 hr1.ne) h1.ne']; ring
    rw [h3]
    exact div_le_div_of_nonneg_right (by linarith) h1.le
  · intro M
    obtain ⟨N, hN⟩ := exists_nat_gt M
    exact ⟨N, by simp [schauderPartialSum, hN]⟩
  · intro n J hJ
    have Jneg : ∀ a, J (-a) = -J a := fun a => by rw [← lin_apply hJ.1, map_neg]; rfl
    refine ⟨fun u v => ?_, fun u => ?_⟩
    · simp only [symmetrizedDot, euclDot, hJ.2, Pi.neg_apply, neg_mul_neg]
      ring
    · simp only [symmetrizedDot, euclDot, hJ.2, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      rw [← sub_eq_add_neg, sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
