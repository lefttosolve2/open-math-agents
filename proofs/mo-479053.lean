import OMAStatements.S_mo_479053
import Mathlib

open OMA.S_mo_479053

theorem OMA.solution : type_of% @OMA.S_mo_479053.main := by
  intro p d n inst hd hn hdiv F L θ m hL hprim hθ
  have injI : Function.Injective (@incl p n inst) :=
    fun x y h => funext fun i => Subtype.ext (congrFun h i)
  have injF : Function.Injective F := by
    intro x y h
    apply injI
    apply L.injective
    simp [hL, h]
  obtain ⟨k,hk⟩ := hdiv
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h m
    apply hprim
    refine ⟨k • x, ?_⟩
    rw [← mul_smul, ← hk]
    apply injF
    rw [map_nsmul, hx, hθ]
  · intro G _ act c N hN hC
    let x := (d-2).factorial • act c m
    have hx : F x = N • m := by
      apply injI
      change incl (F ((d-2).factorial • act c m)) = _
      rw [map_nsmul]
      funext i
      simpa [incl, Pi.smul_apply, hL] using congrFun (hC m) i
    have he : N • θ = p • (k • x) := by
      apply injF
      rw [← mul_smul, ← hk, map_nsmul, map_nsmul, hx, hθ, smul_comm]
    by_contra h
    have hcop := (inst.out.coprime_iff_not_dvd.mpr h).isCoprime
    obtain ⟨a,b,hab⟩ := hcop
    apply hprim
    refine ⟨a • θ + b • (k • x), ?_⟩
    calc
      θ = (a * (p : ℤ) + b * (N : ℤ)) • θ := by simp [hab]
      _ = a • (p • θ) + b • (N • θ) := by simp [add_smul, mul_smul]
      _ = p • (a • θ + b • (k • x)) := by rw [he, smul_add, smul_comm a, smul_comm b]

