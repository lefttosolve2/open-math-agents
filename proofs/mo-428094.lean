import OMAStatements.S_mo_428094
import Mathlib

open OMA.S_mo_428094

theorem OMA.pow428094 {k : Type} [Field k] (n : ℕ) [NeZero n] (q : k) (hq : q ^ n = 1)
    (i : ZMod n) : q ^ i.val = q * q ^ (i - 1).val := by
  have h1 : ((i - 1).val + 1) % n = i.val := by
    have h2 : (((i - 1).val + 1 : ℕ) : ZMod n) = i := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    rw [← ZMod.val_natCast, h2]
  calc q ^ i.val = q ^ (((i - 1).val + 1) % n) := by rw [h1]
    _ = q ^ ((i - 1).val + 1) := (pow_eq_pow_mod _ hq).symm
    _ = q * q ^ (i - 1).val := pow_succ' _ _

theorem OMA.simple428094 (k : Type) [Field k] (n : ℕ) [NeZero n] (q ζ ξ : k)
    (hq : IsPrimitiveRoot q n) (hζ : ζ ≠ 0) (hξ : ξ ≠ 0)
    (W : Submodule k (ZMod n → k)) (hX : ∀ v ∈ W, X (n := n) q ζ v ∈ W)
    (hY : ∀ v ∈ W, Y (n := n) ξ v ∈ W) (hW : W ≠ ⊥) : W = ⊤ := by
  obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).1 hW
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h
    exact hw0 (funext fun j => by_contra fun hj => h ⟨j, hj⟩)
  obtain ⟨lam, hlam⟩ : ∃ lam : ZMod n → k, ∀ j, lam j = ζ * q ^ j.val := ⟨_, fun _ => rfl⟩
  have hlam_inj : Function.Injective lam := by
    intro a b hab
    rw [hlam, hlam] at hab
    have h1 : q ^ a.val = q ^ b.val := mul_left_cancel₀ hζ hab
    exact ZMod.val_injective n (hq.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h1)
  have hXapp : ∀ (v : ZMod n → k) (j : ZMod n), X (n := n) q ζ v j = lam j * v j := by
    intro v j
    rw [hlam]
    rfl
  have hu : ∀ S : Finset (ZMod n), (fun j => (∏ a ∈ S, (lam j - lam a)) * w j) ∈ W := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hwW
    | insert a S ha ih =>
      have h1 := W.sub_mem (hX _ ih) (W.smul_mem (lam a) ih)
      convert h1 using 1
      funext j
      rw [Finset.prod_insert ha]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hXapp]
      ring
  have hei : (Pi.single i (1 : k) : ZMod n → k) ∈ W := by
    have h1 := hu (Finset.univ.erase i)
    obtain ⟨c, hc⟩ : ∃ c : k, c = (∏ a ∈ Finset.univ.erase i, (lam i - lam a)) * w i := ⟨_, rfl⟩
    have hc0 : c ≠ 0 := by
      rw [hc]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a ha => ?_) hi
      exact sub_ne_zero.2 (fun h => (Finset.ne_of_mem_erase ha) (hlam_inj h).symm)
    have h2 : (fun j => (∏ a ∈ Finset.univ.erase i, (lam j - lam a)) * w j)
        = c • (Pi.single i (1 : k) : ZMod n → k) := by
      funext j
      by_cases hji : j = i
      · rw [hji, hc]
        simp
      · rw [Finset.prod_eq_zero (f := fun a => lam j - lam a)
          (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩) (sub_self _),
          zero_mul]
        simp [hji]
    rw [h2] at h1
    have h3 := W.smul_mem c⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h3
  have hYe : ∀ j : ZMod n, Y (n := n) ξ (Pi.single j (1 : k))
      = ξ • (Pi.single (j + 1) (1 : k) : ZMod n → k) := by
    intro j
    funext l
    show ξ * (Pi.single j (1 : k) : ZMod n → k) (l - 1)
      = ξ • (Pi.single (j + 1) (1 : k) : ZMod n → k) l
    by_cases h : l = j + 1
    · rw [h]
      simp
    · have h' : l - 1 ≠ j := fun h2 => h (by rw [← h2]; ring)
      simp [h, h']
  have hall : ∀ m : ℕ, (Pi.single (i + (m : ZMod n)) (1 : k) : ZMod n → k) ∈ W := by
    intro m
    induction m with
    | zero => simpa using hei
    | succ m ih =>
      have h1 := hY _ ih
      rw [hYe] at h1
      have h2 := W.smul_mem ξ⁻¹ h1
      rw [smul_smul, inv_mul_cancel₀ hξ, one_smul] at h2
      have e : i + ((m + 1 : ℕ) : ZMod n) = i + (m : ZMod n) + 1 := by
        push_cast
        ring
      rw [e]
      exact h2
  have hbasis : ∀ j : ZMod n, (Pi.single j (1 : k) : ZMod n → k) ∈ W := by
    intro j
    have h1 := hall (j - i).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h1
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ j, v j • (Pi.single j (1 : k) : ZMod n → k) := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  exact W.sum_mem fun j _ => W.smul_mem _ (hbasis j)

theorem OMA.solution : type_of% @OMA.S_mo_428094.main := by
  intro k _ _ n _ q ζ ξ hq hζ hξ
  constructor
  · apply LinearMap.ext
    intro v
    funext i
    show ζ * q ^ i.val * (ξ * v (i - 1)) = q • (ξ * (ζ * q ^ (i - 1).val * v (i - 1)))
    rw [smul_eq_mul, OMA.pow428094 n q hq.pow_eq_one i]
    ring
  · intro W hX hY
    by_cases hW : W = ⊥
    · exact Or.inl hW
    · exact Or.inr (OMA.simple428094 k n q ζ ξ hq hζ hξ W hX hY hW)
