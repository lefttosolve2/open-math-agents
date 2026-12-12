-- Upstream: statements/mo-422879.lean (declaration OMA.S_mo_422879.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_422879
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422879.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R S _ _ φ θX θY h h0 x hx
    rw [h, hx, h0]
  · intro R _ h2 Sq1 x y hadd hmul hx hy
    have cube : ∀ z, Sq1 z = z ^ 2 → Sq1 (z ^ 3) = z ^ 4 := by
      intro z hz
      have e : z ^ 3 = z * z * z := by ring
      rw [e, hmul, hmul, hz]
      linear_combination h2 (z ^ 4)
    rw [hadd, cube x hx, cube y hy]
  · decide
  · intro C D _ _ dC εC dD εD φ hdd hεε hdε hdm hdd' hεε' hdε' hdm' hφd hφε a b c s t ha hb hc hs ht
    constructor
    · rw [map_sub, hdm, hdm, hs, ht, hc, hdε, ha, hεε]
      simp [mul_assoc]
    · rintro ⟨u, hu⟩ ⟨v, hv⟩
      have hφs : dD (φ s) = φ a * φ b := by rw [← hφd, hs, map_mul]
      have hφt : dD (φ t) = φ b * φ c := by rw [← hφd, ht, map_mul]
      have hφb : dD (φ b) = 0 := by rw [← hφd, hb, map_zero]
      refine ⟨εD (φ s) * v + εD u * φ t - εD u * εD (φ b) * v, ?_⟩
      rw [map_sub, map_mul, map_mul, hφε]
      simp only [map_add, map_sub, hdm', hdε', hεε', map_mul, map_neg, hφs, hφt, hφb, ← hu, ← hv,
        map_zero, neg_zero, zero_mul, mul_zero, add_zero, zero_add]
      noncomm_ring
  · intro mulB dB oneB aB bB cB sB tB mB I
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z
      funext i
      simp only [mulB]
      fin_cases i <;> simp <;> ring
    · intro x
      constructor <;> funext i <;> simp only [mulB, oneB] <;> fin_cases i <;> simp
    · intro x
      funext i
      simp only [dB]
      fin_cases i <;> rfl
    · intro x y
      funext i
      simp only [mulB, dB]
      fin_cases i <;> simp <;> ring
    · rintro x y ⟨hdx, h0, h2, h8⟩ hy
      have hx4 : x 4 = 0 := by simpa [dB] using congrFun hdx 6
      have hx5 : x 5 = 0 := by simpa [dB] using congrFun hdx 7
      have hy4 : y 4 = 0 := by simpa [dB] using congrFun hy 6
      have hy5 : y 5 = 0 := by simpa [dB] using congrFun hy 7
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
        (try funext i) <;> simp only [mulB, dB] <;> (try fin_cases i) <;> simp [h0, h2, h8, hx4, hx5, hy4, hy5]
    · intro x hx h0
      have hx4 : x 4 = 0 := by simpa [dB] using congrFun hx 6
      have hx5 : x 5 = 0 := by simpa [dB] using congrFun hx 7
      refine ⟨fun i => if i = 4 then x 1 * x 2 else if i = 5 then x 2 * x 3 else 0, ?_⟩
      funext i
      simp only [mulB, dB]
      fin_cases i <;> simp [h0, hx4, hx5]
    all_goals try (simp only [mulB, dB, oneB, aB, bB, cB, sB, tB, mB, I]; decide)
    intro D _ dD εD φ hdd hεε hdε hdm hadd hmul hφd hφε hall
    have h0 : φ 0 = 0 := by
      have e := hadd 0 0
      rw [add_zero] at e
      exact (add_eq_left.mp e.symm)
    have hε' : ∀ x, εD (φ x) = φ x := fun x => (hφε x).symm
    have haI : I aB := by simp only [I, dB, aB]; decide
    have hcI : I cB := by simp only [I, dB, cB]; decide
    have hda : dB aB = 0 := by simp only [dB, aB]; decide
    have hdc : dB cB = 0 := by simp only [dB, cB]; decide
    have hdm0 : dB mB = 0 := by simp only [dB, mB]; decide
    have hnm : ¬ I mB := by simp only [I, dB, mB]; decide
    obtain ⟨u, hu⟩ := ((hall aB hda).2 haI)
    obtain ⟨v, hv⟩ := ((hall cB hdc).2 hcI)
    have hφs : dD (φ sB) = φ aB * φ bB := by
      rw [← hφd, ← hmul]; congr 1; simp only [dB, mulB, sB, aB, bB]; decide
    have hφt : dD (φ tB) = φ bB * φ cB := by
      rw [← hφd, ← hmul]; congr 1; simp only [dB, mulB, tB, bB, cB]; decide
    have hφb : dD (φ bB) = 0 := by
      rw [← hφd, show dB bB = 0 by simp only [dB, bB]; decide, h0]
    have hm : φ mB = φ sB * φ cB := by
      rw [← hmul]; congr 1; simp only [mulB, mB, sB, cB]; decide
    have hat : φ aB * φ tB = 0 := by
      rw [← hmul, show mulB aB tB = 0 by simp only [mulB, aB, tB]; decide, h0]
    apply hnm
    refine (hall mB hdm0).1 ⟨φ sB * v + εD u * φ bB * v - εD u * φ tB, ?_⟩
    rw [hm]
    simp only [map_add, map_sub, hdm, hdε, hεε, map_mul, hε', hφs, hφt, hφb, ← hu, ← hv,
      map_zero, neg_zero, mul_zero, add_zero, zero_add, neg_mul, hat, sub_neg_eq_add]
    noncomm_ring
