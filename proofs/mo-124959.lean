import OMAStatements.S_mo_124959
import Mathlib

open Polynomial Finset OMA.S_mo_124959

namespace OMA.X_mo_124959

private def coeff (a : pullback) (i : ℕ) : ℤ := a.val.1.coeff i

private theorem coeff_even (a : pullback) {i : ℕ} (hi : i ≠ 0) : (2:ℤ) ∣ coeff a i := by
  have hh : a.val.1.map (Int.castRingHom (ZMod 2)) = C a.val.2 := a.property
  have he := congrArg (fun p : Polynomial (ZMod 2) => p.coeff i) hh
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  simpa [coeff,Polynomial.coeff_map,Polynomial.coeff_C,hi] using he

private def step (n : ℕ) : Ideal pullback where
  carrier := {a | (∀ i, (2:ℤ) ∣ coeff a i) ∧ (∀ i > n, (4:ℤ) ∣ coeff a i)}
  zero_mem' := ⟨fun i => by simp [coeff],fun i _ => by simp [coeff]⟩
  add_mem' := by
    intro a b ha hb
    change (∀ i, (2:ℤ) ∣ (a.val.1+b.val.1).coeff i) ∧
      (∀ i > n, (4:ℤ) ∣ (a.val.1+b.val.1).coeff i)
    simp only [Polynomial.coeff_add]
    exact ⟨fun i => dvd_add (ha.1 i) (hb.1 i),fun i hi => dvd_add (ha.2 i hi) (hb.2 i hi)⟩
  smul_mem' := by
    intro a b hb
    have hb₂ : ∀ i, (2:ℤ) ∣ coeff b i := hb.1
    have hb₄ : ∀ i > n, (4:ℤ) ∣ coeff b i := hb.2
    change (∀ i, (2:ℤ) ∣ (a.val.1*b.val.1).coeff i) ∧
      (∀ i > n, (4:ℤ) ∣ (a.val.1*b.val.1).coeff i)
    simp only [Polynomial.coeff_mul]
    constructor
    · intro i
      exact dvd_sum fun p _ => dvd_mul_of_dvd_right (hb₂ p.2) _
    · intro i hi
      apply dvd_sum
      rintro ⟨j,k⟩ hp
      have hk : j+k=i := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hj : j=0
      · exact dvd_mul_of_dvd_right (hb₄ k (by omega)) _
      · obtain ⟨u,hu⟩ := coeff_even a hj
        obtain ⟨v,hv⟩ := hb₂ k
        change (4:ℤ) ∣ coeff a j * coeff b k
        refine ⟨u*v,?_⟩
        rw [hu,hv]
        ring

private noncomputable def mon (n : ℕ) : pullback :=
  ⟨(C (2:ℤ)*X^n,0),by
    change (C (2:ℤ)*X^n).map (Int.castRingHom (ZMod 2)) = C (0:ZMod 2)
    rw [Polynomial.map_mul,Polynomial.map_C]
    change C (2:ZMod 2) * _ = C 0
    rw [show (2:ZMod 2) = 0 by decide,map_zero,zero_mul]⟩

private theorem coeff_mon (n i : ℕ) : coeff (mon n) i = if i=n then 2 else 0 := by
  simp [coeff,mon,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,mul_ite,eq_comm]

end OMA.X_mo_124959

open OMA.X_mo_124959

theorem OMA.solution : type_of% @OMA.S_mo_124959.main := by
  intro h
  have hm : Monotone step := fun a b hab x hx => ⟨hx.1,fun i hi => hx.2 i (hab.trans_lt hi)⟩
  let f : ℕ →o Submodule pullback pullback := ⟨step,hm⟩
  obtain ⟨n,hn⟩ := (monotone_stabilizes_iff_noetherian.mpr h) f
  have hp : mon (n+1) ∈ step (n+1) := by
    change (∀ i, (2:ℤ) ∣ coeff (mon (n+1)) i) ∧
      (∀ i > n+1, (4:ℤ) ∣ coeff (mon (n+1)) i)
    simp only [coeff_mon]
    exact ⟨fun i => by split <;> simp,fun i hi => by simp [ne_of_gt hi]⟩
  have he : step (n+1) = step n := (hn (n+1) (by omega)).symm
  rw [he] at hp
  have hd : (4:ℤ) ∣ coeff (mon (n+1)) (n+1) := hp.2 _ (by omega)
  rw [coeff_mon,if_pos rfl] at hd
  norm_num at hd
