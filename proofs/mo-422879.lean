import OMAStatements.S_mo_422879
import Mathlib

theorem OMA.massey {D : Type} [Ring D] (dD : D →+ D) (εD : D →+* D)
    (h2 : ∀ x, εD (εD x) = x) (h3 : ∀ x, dD (εD x) = -εD (dD x))
    (h4 : ∀ x y, dD (x * y) = dD x * y + εD x * dD y)
    (A B C S T u v : D) (hA : A = dD u) (hC : C = dD v) (hB : dD B = 0)
    (hS : dD S = A * B) (hT : dD T = B * C) :
    S * C - εD A * T = dD (εD S * v + εD u * T - εD u * εD B * v) := by
  rw [map_sub, map_add, h4, h4, h4, h4, h3, h3, h3, h2, h2, hS, hT, hB, hA, hC, map_mul, map_zero]
  simp only [map_mul, h2]
  noncomm_ring

theorem OMA.part2 (R : Type) [CommRing R] (hc : ∀ r : R, r + r = 0) (Sq1 : R → R) (x y : R)
    (hadd : ∀ a b, Sq1 (a + b) = Sq1 a + Sq1 b)
    (hmul : ∀ a b, Sq1 (a * b) = Sq1 a * b + a * Sq1 b)
    (hx : Sq1 x = x ^ 2) (hy : Sq1 y = y ^ 2) : Sq1 (x ^ 3 + y ^ 3) = x ^ 4 + y ^ 4 := by
  have key : ∀ z, Sq1 z = z ^ 2 → Sq1 (z ^ 3) = z ^ 4 := by
    intro z hz
    have h2 : Sq1 (z ^ 2) = 0 := by
      rw [sq, hmul, hz]
      have := hc (z ^ 3)
      calc z ^ 2 * z + z * z ^ 2 = z ^ 3 + z ^ 3 := by ring
        _ = 0 := this
    have e : z ^ 3 = z ^ 2 * z := by ring
    rw [e, hmul, h2, hz]; ring
  rw [hadd, key x hx, key y hy]

set_option maxHeartbeats 4000000 in
theorem OMA.part5 : (let mulB : (Fin 9 → ZMod 2) → (Fin 9 → ZMod 2) → (Fin 9 → ZMod 2) :=
      fun x y i =>
        match i.1 with
        | 0 => x 0 * y 0
        | 6 => x 0 * y 6 + x 6 * y 0 + x 1 * y 2
        | 7 => x 0 * y 7 + x 7 * y 0 + x 2 * y 3
        | 8 => x 0 * y 8 + x 8 * y 0 + x 4 * y 3
        | _ => x 0 * y i + x i * y 0
     let dB : (Fin 9 → ZMod 2) → (Fin 9 → ZMod 2) :=
      fun x i =>
        match i.1 with
        | 6 => x 4
        | 7 => x 5
        | _ => 0
     let oneB : Fin 9 → ZMod 2 := fun i => if i = 0 then 1 else 0
     let aB : Fin 9 → ZMod 2 := fun i => if i = 1 then 1 else 0
     let bB : Fin 9 → ZMod 2 := fun i => if i = 2 then 1 else 0
     let cB : Fin 9 → ZMod 2 := fun i => if i = 3 then 1 else 0
     let sB : Fin 9 → ZMod 2 := fun i => if i = 4 then 1 else 0
     let tB : Fin 9 → ZMod 2 := fun i => if i = 5 then 1 else 0
     let mB : Fin 9 → ZMod 2 := fun i => if i = 8 then 1 else 0
     let I : (Fin 9 → ZMod 2) → Prop :=
      fun x => dB x = 0 ∧ x 0 = 0 ∧ x 2 = 0 ∧ x 8 = 0
     (∀ x y z, mulB (mulB x y) z = mulB x (mulB y z)) ∧
     (∀ x, mulB oneB x = x ∧ mulB x oneB = x) ∧
     (∀ x, dB (dB x) = 0) ∧
     (∀ x y, dB (mulB x y) = mulB (dB x) y + mulB x (dB y)) ∧
     (∀ x y, I x → dB y = 0 → I (mulB x y) ∧ I (mulB y x)) ∧
     (∀ x, dB x = 0 → x 0 = 0 → ∃ w, dB w = mulB x x) ∧
     dB aB = 0 ∧ dB bB = 0 ∧ dB cB = 0 ∧
     dB sB = mulB aB bB ∧ dB tB = mulB bB cB ∧
     mulB sB cB - mulB aB tB = mB ∧
     I aB ∧ I cB ∧ dB mB = 0 ∧ ¬ I mB ∧
     (∀ (D : Type) [Ring D] (dD : D →+ D) (εD : D →+* D)
       (φ : (Fin 9 → ZMod 2) → D),
       (∀ x, dD (dD x) = 0) →
       (∀ x, εD (εD x) = x) →
       (∀ x, dD (εD x) = -εD (dD x)) →
       (∀ x y, dD (x * y) = dD x * y + εD x * dD y) →
       (∀ x y, φ (x + y) = φ x + φ y) →
       (∀ x y, φ (mulB x y) = φ x * φ y) →
       (∀ x, φ (dB x) = dD (φ x)) →
       (∀ x, φ x = εD (φ x)) →
       ¬ (∀ x, dB x = 0 → ((∃ u : D, φ x = dD u) ↔ I x)))) := by
  intro mulB dB oneB aB bB cB sB tB mB I
  have dBz : ∀ x, dB x = 0 ↔ x 4 = 0 ∧ x 5 = 0 := by
    intro x
    constructor
    · intro h
      exact ⟨by simpa [dB] using congrFun h 6, by simpa [dB] using congrFun h 7⟩
    · rintro ⟨h4, h5⟩
      funext i; fin_cases i <;> simp [dB, h4, h5]
  have hdBdB : ∀ x, dB (dB x) = 0 := by
    intro x; funext i; fin_cases i <;> simp [dB]
  have hmBeq : mB = mulB sB cB := by
    funext i; fin_cases i <;> simp [mulB, mB, sB, cB]
  have hat : mulB aB tB = 0 := by
    funext i; fin_cases i <;> simp [mulB, aB, tB]
  have hsab : dB sB = mulB aB bB := by
    funext i; fin_cases i <;> simp [mulB, dB, aB, bB, sB]
  have htbc : dB tB = mulB bB cB := by
    funext i; fin_cases i <;> simp [mulB, dB, cB, bB, tB]
  have hdbb : dB bB = 0 := by
    funext i; fin_cases i <;> simp [dB, bB]
  have hIa : I aB := ⟨by funext i; fin_cases i <;> simp [dB, aB], by simp [aB], by simp [aB], by simp [aB]⟩
  have hIc : I cB := ⟨by funext i; fin_cases i <;> simp [dB, cB], by simp [cB], by simp [cB], by simp [cB]⟩
  have hdm : dB mB = 0 := by funext i; fin_cases i <;> simp [dB, mB]
  have hnIm : ¬ I mB := by
    rintro ⟨_, _, _, h⟩; simp [mB] at h
  refine ⟨?_, ?_, hdBdB, ?_, ?_, ?_, by funext i; fin_cases i <;> simp [dB, aB], hdbb,
    by funext i; fin_cases i <;> simp [dB, cB], hsab, htbc, by rw [hat, sub_zero, hmBeq],
    hIa, hIc, hdm, hnIm, ?_⟩
  · intro x y z; funext i; fin_cases i <;> simp [mulB] <;> ring
  · intro x; constructor <;> (funext i; fin_cases i <;> simp [mulB, oneB])
  · intro x y; funext i; fin_cases i <;> simp [mulB, dB] <;> ring
  · rintro x y ⟨hx, hx0, hx2, hx8⟩ hy
    rw [dBz] at hx hy
    obtain ⟨hx4, hx5⟩ := hx
    obtain ⟨hy4, hy5⟩ := hy
    refine ⟨⟨(dBz _).2 ⟨?_, ?_⟩, ?_, ?_, ?_⟩, ⟨(dBz _).2 ⟨?_, ?_⟩, ?_, ?_, ?_⟩⟩ <;>
      simp [mulB, hx0, hx2, hx8, hx4, hx5, hy4, hy5]
  · intro x hx hx0
    rw [dBz] at hx
    obtain ⟨hx4, hx5⟩ := hx
    refine ⟨fun i => if i = 4 then x 1 * x 2 else if i = 5 then x 2 * x 3 else 0, ?_⟩
    funext i; fin_cases i <;> simp [mulB, dB, hx0, hx4, hx5]
  · intro D _ dD εD φ h1 h2 h3 h4 hadd hmul hd hε hiff
    have hφ0 : φ 0 = 0 := by
      have := hadd 0 0
      simp only [add_zero] at this
      simpa using this
    obtain ⟨u, hu⟩ := (hiff aB hIa.1).2 hIa
    obtain ⟨v, hv⟩ := (hiff cB hIc.1).2 hIc
    have hB : dD (φ bB) = 0 := by rw [← hd, hdbb, hφ0]
    have hS : dD (φ sB) = φ aB * φ bB := by rw [← hd, hsab, hmul]
    have hT : dD (φ tB) = φ bB * φ cB := by rw [← hd, htbc, hmul]
    have hm : φ mB = φ sB * φ cB - εD (φ aB) * φ tB := by
      rw [← hε aB, ← hmul aB tB, hat, hφ0, sub_zero, hmBeq, hmul]
    have := OMA.massey dD εD h2 h3 h4 (φ aB) (φ bB) (φ cB) (φ sB) (φ tB) u v hu hv hB hS hT
    exact hnIm ((hiff mB hdm).1 ⟨_, hm.trans this⟩)

theorem OMA.solution : type_of% @OMA.S_mo_422879.main := by
  refine ⟨?_, OMA.part2, by decide, ?_, OMA.part5⟩
  · intro R S _ _ φ θX θY h h0 x hx
    rw [h, hx, h0]
  · intro C D _ _ dC εC dD εD φ hC1 hC2 hC3 hC4 hD1 hD2 hD3 hD4 hφd hφε a b c s t
      ha hb hc hs ht
    refine ⟨?_, ?_⟩
    · rw [map_sub, hC4, hC4, hC3, hs, ht, hc, ha, hC2]
      simp only [map_zero, neg_zero, zero_mul, mul_zero, add_zero, zero_add, mul_assoc, sub_self]
    · rintro ⟨u, hu⟩ ⟨v, hv⟩
      have hB : dD (φ b) = 0 := by rw [← hφd, hb, map_zero]
      have hS : dD (φ s) = φ a * φ b := by rw [← hφd, hs, map_mul]
      have hT : dD (φ t) = φ b * φ c := by rw [← hφd, ht, map_mul]
      rw [map_sub, map_mul, map_mul, hφε]
      exact ⟨_, OMA.massey dD εD hD2 hD3 hD4 (φ a) (φ b) (φ c) (φ s) (φ t) u v hu hv hB hS hT⟩
