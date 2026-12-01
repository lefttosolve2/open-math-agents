import OMAStatements.S_mo_278909
import Mathlib
open OMA.S_mo_278909
namespace OMA.M278909
variable {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]
private def Ret (U : Submodule S M) := ∃ p : Module.End S M, (∀ x, p x ∈ U) ∧ ∀ x ∈ U, p x = x
private theorem retInf (h : IsBaer S M) (D : Set (Submodule S M)) (hd : ∀ U ∈ D, Ret U) : Ret (sInf D) := by
  classical
  let A := annihilator (sInf D)
  obtain ⟨B,hB⟩ := h (sInf D)
  let P := A.projectionOnto B hB
  let e : Module.End S M := P 1
  have he : ∀ x ∈ sInf D, e x = 0 := (P 1).property
  have hmul (f : Module.End S M) (hf : f ∈ A) : f.comp e = f := by
    have h1 := P.map_smul f (1 : Module.End S M)
    have h2 := Submodule.projectionOnto_apply_left hB (⟨f,hf⟩ : A)
    change P (f * 1) = f • P 1 at h1
    rw [mul_one] at h1
    exact congrArg Subtype.val (h1.symm.trans h2)
  refine ⟨LinearMap.id - e, ?_, ?_⟩
  · intro x
    apply Submodule.mem_sInf.mpr
    intro U hU
    obtain ⟨q,hq,hq'⟩ := hd U hU
    let f : Module.End S M := LinearMap.id - q
    have hf : f ∈ A := by
      intro z hz
      change z - q z = 0
      rw [hq' z (sInf_le hU hz), sub_self]
    have hx := LinearMap.congr_fun (hmul f hf) x
    have hz : f (x - e x) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hx.symm
    change (x - e x) - q (x - e x) = 0 at hz
    change x - e x ∈ U
    rw [sub_eq_zero.mp hz]
    exact hq _
  · intro x hx
    change x - e x = x
    rw [he x hx, sub_zero]
end OMA.M278909
open OMA.M278909
theorem OMA.solution : type_of% @OMA.S_mo_278909.main := by
  classical
  intro R _ N K _ _ _ _ hN _ hIK hJN
  obtain ⟨i,r,hri⟩ := hIK
  obtain ⟨j,s,hsj⟩ := hJN
  have ri (x : N) : r (i x) = x := LinearMap.congr_fun hri x
  have sj (y : K) : s (j y) = y := LinearMap.congr_fun hsj y
  let F (U : Submodule Rᵐᵒᵖ N) := (U.map i).comap s
  have monoF : Monotone F := fun _ _ h => Submodule.comap_mono (Submodule.map_mono h)
  have retF (U : Submodule Rᵐᵒᵖ N) (hU : Ret U) : Ret (F U) := by
    obtain ⟨p,hp,hp'⟩ := hU
    let q := (LinearMap.id - j.comp s) + j.comp (i.comp (p.comp (r.comp s)))
    have hq (x : N) : q x = x - j (s x) + j (i (p (r (s x)))) := rfl
    refine ⟨q, ?_, ?_⟩
    · intro x
      refine ⟨_,hp (r (s x)), ?_⟩
      rw [hq, map_add, map_sub, sj, sj, sub_self, zero_add]
    · rintro x ⟨z,hz,he⟩
      change i z = s x at he
      rw [hq, ← he, ri, hp' z hz, sub_add_cancel]
  let D := {U : Submodule Rᵐᵒᵖ N | Ret U ∧ F U ≤ U}
  let W := sInf D
  have hw : Ret W := retInf hN D (fun _ h => h.1)
  have hle : F W ≤ W := by
    apply le_sInf
    intro U hU
    exact (monoF (sInf_le hU)).trans hU.2
  have hge : W ≤ F W := sInf_le (show F W ∈ D from ⟨retF W hw, monoF hle⟩)
  obtain ⟨p,hp,hp'⟩ := hw
  let t := LinearMap.id - p
  have ht (x : N) : t x = x - p x := rfl
  have tw (x : N) (hx : x ∈ W) : t x = 0 := by rw [ht,hp' x hx,sub_self]
  have pt (x : N) : p (t x) = 0 := by rw [ht,map_sub,hp' _ (hp x),sub_self]
  let f := i.comp p + s.comp t
  have hf (x : N) : f x = i (p x) + s (t x) := rfl
  refine ⟨LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_), ?_⟩⟩
  · intro x hx
    have he : s (t x) = -i (p x) := by rw [hf,add_comm] at hx; exact eq_neg_of_add_eq_zero_left hx
    have hm : t x ∈ W := hle (show t x ∈ F W from ⟨-p x,W.neg_mem (hp x), by rw [map_neg,he]⟩)
    have hz : t x = 0 := (hp' _ hm).symm.trans (pt x)
    rw [hf,hz,map_zero,add_zero] at hx
    have hz' : p x = 0 := by simpa only [ri,map_zero] using congrArg r hx
    simpa only [ht,hz',sub_zero] using hz
  · intro y
    obtain ⟨a,ha,hea⟩ := hge (hp (j y))
    change i a = s (p (j y)) at hea
    refine ⟨a + t (j y), ?_⟩
    rw [map_add,hf,hf,hp' a ha,tw a ha,map_zero,add_zero,pt,map_zero,zero_add,ht (t (j y)),pt,sub_zero,hea,ht,map_sub,sj]
    abel
